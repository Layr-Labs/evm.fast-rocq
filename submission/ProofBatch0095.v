From Candidate Require Import ProofBatch0012 ProofBatch0054 ProofBatch0053 ProofBatch0056 ProofBatch0057 ProofBatch0009 ProofBatch0000 ProofBatch0049 ProofBatch0061 ProofBatch0035 ProofBatch0024 ProofBatch0094 ProofBatch0022 ProofBatch0055 ProofBatch0047 ProofBatch0062 ProofBatch0042 ProofBatch0014 ProofBatch0005 ProofBatch0034 ProofBatch0063 ProofBatch0026 ProofBatch0015 ProofBatch0027 ProofBatch0046 ProofBatch0013 ProofBatch0051 ProofBatch0004 ProofBatch0018 ProofBatch0038 ProofBatch0043 ProofBatch0006 ProofBatch0037 ProofBatch0036 ProofBatch0023 ProofBatch0001 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0044 ProofBatch0030 ProofBatch0041 ProofBatch0028 ProofBatch0070 ProofBatch0019 ProofBatch0073 ProofBatch0058 ProofBatch0011 ProofBatch0007 ProofBatch0003 ProofBatch0025 ProofBatch0045 ProofBatch0020 ProofBatch0081 ProofBatch0084 ProofBatch0092 ProofBatch0089 ProofBatch0065 ProofBatch0088 ProofBatch0080 ProofBatch0082 ProofBatch0060 ProofBatch0059 ProofBatch0078 ProofBatch0087 ProofBatch0077 ProofBatch0071 ProofBatch0067 ProofBatch0072 ProofBatch0066 ProofBatch0064 ProofBatch0010 ProofBatch0033 ProofBatch0068 ProofBatch0031 ProofBatch0069 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0076 ProofBatch0074 ProofBatch0075 ProofBatch0090 ProofBatch0086 ProofBatch0079 ProofBatch0085 ProofBatch0083 ProofBatch0093 ProofBatch0091.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QczQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfv QbN Qaw Qc4 Qb0 QxF Qgh Qc5 QY QT QiQ QU QcR Q2K Qb4 Q1C Qev Qap QaO Qdlq Qcb Q5v QaR Qa6 Qet Qk0 QjA Qai Qbd Qaf QJ Qac QaP QckK QeO Qaa QN Qar QG QhV Qaz QbB Qdd Qad Qkm QPk Qd1 Qox.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import QeG QeI.
Theorem beacon_rows_at_entry input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\journal_output_state first bo arr(n2w 0) /\forall fin ret,
evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists after last frame msg te before returned out tx log builder target,gas_cell after frame 64=panSem.Word(n2w 30000000) /\(exists rc fee,(fee=0 \/fee=100 \/fee=3000) /\forall post,reached (function_body guestFn_process_unchecked_system_transaction)first prepared post -> singleton_root post frame rc /\spendable post frame+fee=30000000) /\has_word first(strlit "target")target /\gas_cell after msg 104=panSem.Word target /\
(forall q probe,reached QG.entry_call start q probe ->memory probe target=memory after target ->installed_index_miss probe target) /\
reached (function_body guestFn_process_unchecked_system_transaction)first process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\(exists fence first_tab,active_message_tables after bs pl rows n bo arr tx log builder msg fence first_tab /\lookup_handles after bs pl rows n bo arr tx log builder msg fence first_tab /\exists hp other,heap_ptr_at after hp /\linked_access_group after hp msg other /\child_message_links after frame msg /\(exists a b,child_access_rows after hp frame a b /\w2n bs<=w2n(table_address a) /\w2n bs<=w2n(table_address b)) /\saved_table after frame 168 264 /\saved_table after frame 176 272) /\(system_recipient_inputs after msg bs /\message_warm_handle after frame msg) /\
reached (function_body guestFn_process_unchecked_system_transaction)first system_incorporate_then_mark before /\has_word before(strlit "out")out /\state_frame before=state_frame returned.
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(first_beacon_table_groups input ctxt s0 k first lower D Root Cut U P)
as(b0 & f0 & hdr & bo & arr & pl & rows & n & bs & At0 & _ & Frame0 & _ & J0 & Input & KeyEnd & Head & I0 & B0).
assert(b0=b)by exact(unique_beacon_call_state start b0 b (evaluate_decls_functions _ guestAst s0 D) At0 At);subst b0.
assert(F:state_frame first=state_frame f0)by congruence.
assert(Journal:journal_output_state first bo arr(n2w 0)).
{ change(journal_output_state(state_frame first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:initial_block_tables first bs).
{ change(initial_block_tables(state_frame first)bs);rewrite F;exact I0. }
assert(Builder:installed_builder_regions first(w2n arr+128)).
{ change(installed_builder_regions(state_frame first)(w2n arr+128));rewrite F;exact B0. }
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
assert(HeapFloor:allocated_through(w2n(block_key_address bs)+64)(globals first)).
{ destruct Journal as(hp & key & log & b0 & tab & _ & _ & _ & _ & _ & _ & _ & Gap & (_ & _ & (h & Ptr & Fit) & _) & _);exists h;split;[exact Ptr|lia]. }
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret Run Time.
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
destruct(indexed_ordered_child_rows input ctxt s0 k first fin lower bs pl rows n bo arr ret D (reached_trans _ _ _ _ _ _ At First) U P ltac:(lia) Run ltac:(lia) B Group Initial HeapFloor Floor KeyLo)as(after & last & frame & msg & te & before & returned & out & tx & log & builder & target & Target & Word & Code & Rest).
pose proof Rest as(Child & Exec & _ & Layout & _).
assert(Prep:reached(function_body guestFn_process_unchecked_system_transaction)first preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(returning_system_prepared_meter input ctxt s0 k first fin lower bs pl rows n bo arr ret D (reached_trans _ _ _ _ _ _ At First) U P ltac:(lia) Run ltac:(lia) B Group Floor KeyLo)
as(a & z & c & m & rc & g & A & E & _ & RootAt & _ & Paid & _ & _ & _ & finish & fee & value & _ & Fee & _ & _ & _ & _ & All & _).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(a=after)by(exact(unique_system_preparation first a after (path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ At First)) A Prep));subst a.
rewrite Exec in E;injection E as <- _.
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Paid|];split;[exists rc,fee;exact(conj Fee All)|];split;[exact Target|];split;[exact Code|split;[|exact Rest]].
intros q probe Reach Eq;apply(first_beacon_operand_frame input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) U P q probe Reach);now rewrite Eq,Word.
Qed.
End QczQ.

Module Qdlr.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import QFa Qh7 Qgh Qc5 QzU Qqq QbE.
Import Quc Qcm QarA QOF Qdc.
Import QaFP QdR.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qh7 Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import Q68.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q8j.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.

Import Qajo.
End Qdlr.

Module Qdls.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhJ Qdd QaK Qawc Qao Qaj QaI QaC QaG QaA Qau Qpb QJ Qaf QeX.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QazS QaAD Qco Qae Qad Qab QGP QaW QfD.
Lemma heap_away_child child a:frame_record child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L & Bound & _) Low i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma refill_call_free_word {F}(s t:state 64 F)child a:
mapped s ->frame_record child ->active_child s child ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(refill_call,s)=(None,t) ->
locals t=locals s /\active_child t child /\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in *.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(active_child mid child);unfold active_child;rewrite(full_globals_sound _ _ (preserves_key_sound _ 0) _ Check en mid _ (proj1 M) Body);exact Ev|].
apply(refill_frame_writes en mid child left spill v Ev L0 S Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma halt_call_free_word {F}(s t:state 64 F)child err a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "perr")err ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->
evaluate(halt_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
apply(halt_frame_writes en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma cleanup_free_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->a<>(msg+n2w 48)%w ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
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
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & _ & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_free_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_free_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply Low;lia].
Qed.
End Qdls.

Module Qdlt.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import Qco.
Import QFh QyR Qe4 Qfk Q4I QhK Qfa.
Import QJs Qaq QbE Qg2 Qqq Qa5n QUy.
Import Qa6 Qfy Qa9 QaH Qam QbLG Qgh Qb2 Qd4 Qc5.
Import Qbh QaX QqM.
Lemma cleanup_output_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
child_access_rows s floor child a b ->child_message_links s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off [48] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell s child off) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(h & H & Al & Lim & R').
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fence & Top & First & _).
assert(h=hp)by(change(heap_ptr_at s h)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i [48] ->i<=168)by(intros i [<-|[]];lia).
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End).
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence (w2n first-w2n fence) base len Reg Seg);unfold segment_apart in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[]];lia]. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split;[unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !C,!M by auto;exact L.
Qed.
End Qdlt.

Module Qdlu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhJ Qdd QaK Qawc Qao Qaj QaI QaC QaG QaA Qau Qpb QJ Qaf QeX.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QazS QaAD Qco Qae Qad Qab QGP QaW QfD.
Import QazV Qac Qd2 Qawc QaCZ QadY Qvg Qai Qio QuC.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QXO Qaw Qbn Qaqt Qdls Qdlt Qgh Qc5 Qqq QaH Qav.
Theorem cleanup_child_rows {F}(s t:state 64 F) child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run Rt R L.
pose proof G as(hp & _ & _ & _ & H & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(cleanup_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt H R L Dom Byte).
- intros addr Bound Away;exact(cleanup_heap_word s t child msg bank err rv addr M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48 (or_introl eq_refl)) Run).
- intros j J;unfold gas_cell;apply(cleanup_free_word s t child msg bank err rv _ M Fr Ev Msg Bank Err);try exact Run.
+ intros off Small X Y Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(w2n hp<=scratchStart)in Hi;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);pose proof(proj1 Fr);lia.
Qed.
Theorem matched_handler_child_rows {F}(start h t:state 64 F) lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
owns fence(w2n first-w2n fence) ->message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->(forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->child_access_rows h floor child a b ->child_message_links h child msg ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run Cover R L.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
assert(Gu:message_tables_owning u bs tx msg fence first owns)by(change(message_tables_owning(state_frame u)bs tx msg fence first owns);now rewrite Frame).
apply(cleanup_child_rows u t child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b (mapped_preserved _ _ _ _ Call Mh) Fr);try assumption.
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;rewrite Names;exact Msg.
- unfold has_word;rewrite Names;exact Bank.
- unfold has_word;rewrite Names;exact Err.
- apply seed_runtime_message;exact(narrow_message_tables u bs tx msg fence first owns _ Cover Gu).
- exact(child_access_rows_frame h u _ _ _ _ Frame R).
- exact(child_message_links_frame h u _ _ (f_equal (@memory _ _)Frame)L).
Qed.
End Qdlu.

Module Qdlv.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import QFa Qh7 Qgh Qc5 QzU Qqq QbE.
Import Quc Qcm QarA QOF Qdc.
Import QaFP QdR.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qh7 Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import Q68.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q8j.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.

Import Qajo.
Import QckG QckH QGn QjA.
Import Qaj8 QgD Qcq.
End Qdlv.

Module Qdlw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhJ Qdd QaK Qawc Qao Qaj QaI QaC QaG QaA Qau Qpb QJ Qaf QeX.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QazS QaAD Qco Qae Qad Qab QGP QaW QfD.
Import QazV Qac Qd2 Qawc QaCZ QadY Qvg Qai Qio QuC.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qag QaTz QjA QGn Qaw QaH QcON QaiP Qi5 Q21 QbE.
Theorem cleanup_lookup_handles {F}(s t:state 64 F) child bs pl rows n bo arr tx log builder msg fence first bank err rv:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Msg Bank Err ((Rt & Code & Idx) & Ord) G Run;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores Checks s t _ (proj1 M) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(cleanup_message_tables s t child bs tx msg fence first _ bank err rv M Fr Ev Msg Bank Err (or_intror(conj eq_refl eq_refl)) G Run)as Gt.
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a L Away;exact(cleanup_heap_word s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) Away Run)).
split;[split;[exact(seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Gt)|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros a Fit Away;apply Keep;[exact Fit|apply Away;lia]]]|].
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall j,j=152 \/j=160 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j J;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|intros E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite (Slots 152 (or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Ord.
Qed.
Theorem matched_handler_lookup_handles {F}(start h t:state 64 F) lower child bs pl rows n bo arr tx log builder msg fence first rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
lookup_handles h bs pl rows n bo arr tx log builder msg fence first ->active_message_tables h bs pl rows n bo arr tx log builder msg fence first ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P At Time Fr Ev Msg Snap Ix G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
assert(Gu:active_message_tables u bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame u)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
pose proof(lookup_handles_data h u bs pl rows n bo arr tx log builder msg fence first Ix (f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))as Iu.
apply(cleanup_lookup_handles u t child bs pl rows n bo arr tx log builder msg fence first bank err rv (mapped_preserved _ _ _ _ Call Mh) Fr);try assumption.
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;rewrite Names;exact Msg.
- unfold has_word;rewrite Names;exact Bank.
- unfold has_word;rewrite Names;exact Err.
Qed.
End Qdlw.

Module Qdlx.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import QFa Qh7 Qgh Qc5 QzU Qqq QbE.
Import Quc Qcm QarA QOF Qdc.
Import QaFP QdR.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qh7 Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import Q68.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q8j.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.

Import Qajo.
Import QckG QckH QGn QjA.
Import QaRu Qb2Q.
Import QbQN.
Import QckI QbD.
Theorem metered_child_startup_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand hp0 account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
child_access_rows s hp0 child account storage ->child_message_links s child msg ->w2n bs<=w2n(table_address account) ->w2n bs<=w2n(table_address storage) ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
has_word sys(strlit "target")operand ->gas_cell s msg 104=Word operand ->placed_stack s child ->
exists raised finish hp acc,(raised=true ->cell_nat s child 64<3000) /\lookup_handles finish bs pl rows n bo arr tx log builder msg fence first /\child_access_rows finish hp child acc storage /\child_message_links finish child msg /\active_message_tables finish bs pl rows n bo arr tx log builder msg fence first /\journal_child_exit raised s finish t (ValWord child) /\FLOOKUP(globals finish)journal_key=FLOOKUP(globals s)journal_key /\active_child finish child /\memaddrs finish=memaddrs s /\be finish=be s /\(raised=false ->(placed_stack finish child /\gas_cell finish child 16=gas_cell s child 16 /\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell finish rec 16=gas_cell s rec 16)) /\gas_cell finish msg 32=gas_cell s msg 32 /\dispatch_startup_fields s finish child msg /\(gas_cell finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run BoundTarget Operand Stack.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(journal_child_preparation_path s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit)].
{ exists false,s,hp0,account;split;[discriminate|];split;[exact Ix|];split;[exact Rows|split;[exact Links|]];split;[exact Group|split;[exact Skip|split;[reflexivity|split;[exact(proj1(proj2 Layout))|split;[reflexivity|split;[reflexivity|]]]]]].
intros _;split;[exact(conj Stack(conj eq_refl(fun _ C _ _=>conj C eq_refl)))|split;[reflexivity|split;[|right;reflexivity]]];destruct Inputs as(ptr & _ & _ & To & _ & Code & Flag & _);exact(conj Link(conj Flag(or_intror(eq_trans Code(eq_sym To))))). }

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w).
{ intros f Choice;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:child_access_rows depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit)) Rows)).
pose proof(child_message_links_frame s depth _ _ Mem Links)as Ld.
pose proof(lookup_handles_data s depth bs pl rows n bo arr tx log builder msg fence first Ix Eq ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit)))as Id.
pose proof(lookup_handles_data depth dispatch bs pl rows n bo arr tx log builder msg fence first Id (f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))as Ie.
destruct(indexed_dispatch_guard_rows input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ie Ge Order Floor Ord hp0 account storage (child_access_rows_frame depth dispatch _ _ _ _ Frame Rd)(child_message_links_frame depth dispatch _ _ (f_equal (@memory _ _)Frame)Ld) LA LB Eval)as(gate & z & hp1 & Gate & Body & Same & G & Ig & Pair & WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ dispatch _ _ (proj1 Me) dispatch_keeps_ev Gate));exact Edispatch).
pose proof(reached_trans _ _ _ _ _ _ Child From)as Active.
destruct(indexed_delegation_guard_exit input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P Time Edispatch Cells (proj2 LinkE) Egate Rec G Ig Order Floor Pair WarmLinks LA LB Ord Body)as(Iz & top & acc & Rz & Lz).
assert(HandleG:message_warm_handle gate child msg).
{ exists(load_table(memory gate)child 168);split;[exact Egate|split;[apply load_cell_word|rewrite(proj1 WarmLinks);apply load_cell_word]]. }
pose proof(delegation_guard_tables input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Active Gate U P Time Edispatch Cells Rec (proj2 LinkE) G Order Floor (fun _=>HandleG) Body)as Gz.
assert(Fz:state_frame finish=state_frame z)by(now rewrite End,Same).
assert(J:FLOOKUP(globals finish)journal_key=FLOOKUP(globals depth)journal_key).
{ apply(empty_depth_keeps_journal depth finish child msg te _ Md Ev Rec Cells K Sized Te Zero PrepRun);destruct raised;reflexivity. }
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun)as GEv.
assert(Fields:raised=false ->(placed_stack finish child /\gas_cell finish child 16=gas_cell s child 16 /\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell finish rec 16=gas_cell s rec 16)) /\gas_cell finish msg 32=gas_cell s msg 32 /\dispatch_startup_fields s finish child msg /\(gas_cell finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
{ intros ->;split.
2:{ assert(O:dispatch_order dispatch(child+n2w 112)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
split.
{ pose proof(system_dispatch_recipient input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval)as R32.
change(gas_cell(state_frame finish)msg 32=gas_cell s msg 32);rewrite End;change(gas_cell ended msg 32=gas_cell s msg 32);rewrite R32.
change(gas_cell(state_frame dispatch)msg 32=gas_cell s msg 32);rewrite Frame;unfold gas_cell;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem). }
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval)as(Lk & Transfer & Code).
assert(Oe:gas_cell dispatch msg 104=Word operand).
{ change(gas_cell(state_frame dispatch)msg 104=Word operand);rewrite Frame;change(gas_cell depth msg 104=Word operand);unfold gas_cell;rewrite Mem;exact Operand. }
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval BoundTarget Oe)as WordOr.
split.
2:{ change(gas_cell(state_frame finish)msg 168=Word(n2w 1) \/memory(state_frame finish)operand=memory s operand);rewrite End;destruct WordOr as[Flag|Held];[now left|right];change(memory ended operand=memory s operand);rewrite Held;change(memory(state_frame dispatch)operand=memory s operand);rewrite Frame;change(memory depth operand=memory s operand);now rewrite Mem. }
destruct InputsE as(ptr & _ & _ & To & _ & CodeAddr & Flag & _).
assert(Target:gas_cell dispatch msg 24=gas_cell s msg 24)by(change(gas_cell(state_frame dispatch)msg 24=gas_cell s msg 24);rewrite Frame;change(gas_cell depth msg 24=gas_cell s msg 24);unfold gas_cell;now rewrite Mem).
change(dispatch_startup_fields s (state_frame finish)child msg);rewrite End;change(dispatch_startup_fields s ended child msg).
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|destruct Code as[Disabled|NoChange];[now left|right;congruence]]]. }
assert(Words:forall j,List.In j [8;16;232] ->gas_cell finish child j=gas_cell s child j).
{ intros j Member;assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_stack_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) Member O Eval)as Held.
change(gas_cell(state_frame finish)child j=gas_cell s child j);rewrite End;change(gas_cell ended child j=gas_cell s child j);rewrite Held.
change(gas_cell(state_frame dispatch)child j=gas_cell s child j);rewrite Frame;change(gas_cell depth child j=gas_cell s child j);unfold gas_cell;now rewrite Mem. }
split.
2:{ split;[exact(Words 16 ltac:(cbn;auto))|].
intros rec Cur Low Gap;split.
{ pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) depth finish _ (proj1 Md) PrepRun)as GC;rewrite GC,Gl;exact Cur. }
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(O:dispatch_order dispatch y)by(exact(opened_record_order_at_dispatch start s depth dispatch lower child rec y M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At Cur ltac:(lia))).
pose proof(system_dispatch_record_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) ltac:(lia) O Eval)as Held.
change(memory(state_frame finish)y=memory s y);rewrite End;change(memory ended y=memory s y);rewrite Held.
change(memory(state_frame dispatch)y=memory s y);rewrite Frame;exact(f_equal(fun m=>m y)Mem). }
destruct Stack as(base & h & cap & fp & sp & Ptr & Ht & Cap & Size & Limit & Low & Fits & Sp & Fp & Floor0 & Ordered & Upper).
assert(O:scratch_order(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(normal_depth_scratch_order depth finish rv _ (proj1 Md) O PrepRun)as(f & p & FpEnd & Sz & Both).
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor depth finish _ (proj1 Md) PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as <-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists raised,finish,top,acc;split.
{ intros Raised;subst raised.
assert(Orders:forall j,List.In j [64;192] ->dispatch_order dispatch(child+n2w j)%w).
{ intros j slot;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
destruct slot as[<-|[<-|[]]];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_gas_result input ctxt s0 k sys dispatch ended true val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord 168(or_introl eq_refl)) Orders Eval)
as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame)Mem)).
change(cell_nat dispatch child 64<3000)in Result;unfold cell_nat,gas_cell;rewrite <-In;exact Result. }
split;[exact(lookup_handles_data z finish bs pl rows n bo arr tx log builder msg fence first Iz (f_equal (@memory_globals _) Fz)(f_equal (@memaddrs _ _) Fz)(f_equal (@be _ _) Fz))|];split;[exact(child_access_rows_frame z finish _ _ _ _ Fz Rz)|split;[exact(child_message_links_frame z finish _ _ (f_equal (@memory _ _)Fz)Lz)|]];split;[change(active_message_tables(state_frame finish)bs pl rows n bo arr tx log builder msg fence first);now rewrite Fz|split;[exact Exit|split;[now rewrite J,Gl|split;[unfold active_child;now rewrite GEv|]]]].
pose proof(evaluate_invariants _ _ _ _ PrepRun)as(DomF & _ & ByteF & _);split;[now rewrite DomF,(proj2 Md),(proj2 M)|split;[rewrite ByteF;exact(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit))|exact Fields]].
Qed.
End Qdlx.

Module Qdly.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox Qbm QgN QEU Qc6 Qab.
Import QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qbl Qce Q8Z QbC Qaq QaC QaI Qk9 Qd2 Qca.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QZ QnJ Q5b.
Import asm.
Import panLang.
Import Qfa QP9 QLm.
Import Parameters.
Import QlB.
Import Quc Qns Qpl Qaa.
Import QCe QCf.
Import QI4 Qbv QqD Qs4 QbS QhR Qak Qav.
Import SourceSemantics Parameters.




Import Qabs.

Import QhQ QhK QavI.
Import QayM QNf Qh5.


Import QqK QvW Qb5 QeW Qr3.
Import Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM.
Import QpW QoN.
Import Qak Qao.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox QgN QEU Qc6 Qab.
Import QFQ.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QnJ Q5b.
Import Qfa QP9 QLm.
Import QlB.
Import Quc Qns Qpl.
Import QCe QCf.
Import Q7F.
Import Qpq.
Import QC9 QmU.
Import QvJ QGu QGI Qoj.
Import QQa QaGj Q5t QanN Qag9.
Import QHA Q4r Qkn QO2 QaIw Qay.
Import Qacs QjC Qqr Qnb.
Import Qai QbJ Qaap Qd7 Qc2 Qce.
Import Qa9b Qca QaG Qtt QIE.
Import QaO Qcn QaA Qeo QaL QRZ Qwo QK3 Qatr Qanx QgK Qb6 Qaa.
Import Qad Qbs Qae QuC Qaw Qbg Qvi Qbm QaK.
Import QeO QaI QSI Qaq QyM Qet QZ Qhe QgT.
Import Qqu Qct QdR Qjl Qkl.
Theorem initialized_empty_preparation_stack input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec /\gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(returned_frame_open_length op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Run)as Len.
pose proof(open_preserves_arenas op z _ Mo Arena Run Logic.I)as Az.
destruct(opened_placed_stack op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & Height);rewrite Ret in Ret';injection Ret' as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|change(gas_cell(state_frame s)c 16=panSem.Word(n2w 0));now rewrite End].
change(startup_stack(state_frame s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in *;rewrite <-(f_equal (@globals _ _) End:globals s=globals z);exact Es.
Qed.
End Qdly.

Module Qdlz.
Import QRZ.
Import QxF.
Import Qaw.
Import Qdd QaR QbB.
Import QvX Qcb.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qaez Qb4 Qd1 QcR Qc4 Qb0.
Import QeO Qet Qpb Qk0.

Import QQn QGO Qh7 Qa6 QFa Q3k.
Import QiQ.
Import QaR.
Import Qaav Qmn Qajd QSI Qcn Qjr Q2K QfA QVs QaD.
Import Qbz Qff Qaq Qlt QfD Qca QbM QeN Qbk Qah QaK.
Import QdP Qa8.
Lemma exception_stack_height {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 16=gas_cell s ev 16.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [8;16;232] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep 16 ltac:(cbn;auto)))).
Qed.
End Qdlz.

Module Qb39.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import QBv QfA Q2K ProtectedGlobal Qah Qqj Qa0c QU Qab Qae Qad QuC Qaw Qaj QQ.
Import Parameters.

Import QdP Qjt QvO QaK.
Import Qct Qdlz.
Lemma height_same_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->gas_cell t ev 16=gas_cell s ev 16.
Proof. intro E;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem quiet_start_height {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t ev 16=gas_cell s ev 16.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:gas_cell before ev 16=gas_cell s ev 16 /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
split;[exact(height_same_data s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst)(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
destruct(startup_stack_data s st ev rec Same Live)as(V & R & B & P).
pose proof(exception_stack_height st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(height_same_data u before ev(f_equal (@memory_globals F) Res)),Height;exact(height_same_data s st ev Same)|change(FLOOKUP(globals(state_frame before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(height_same_data last t ev End),<-H.
destruct(startup_tail_writes _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold gas_cell;[now rewrite Same|apply Safe].
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qb39.

Module QdlA.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qh7 Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK QaW Qab QaK.
Import QaiP Qbg.
Import Qaav.
Import Qalk.
Import QHh Qajo QdP Qct.
Import Qdlr Qdlu Qgh Qc5 Qqq QzU QaH Qar.
Import Qdlv Qdlw QGn QjA.
Import Qdlx Qdly Qb39.
Import Qcat.
Import QbD.
Theorem metered_child_continuation_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
child_access_rows s floor child account storage ->child_message_links s child msg ->w2n bs<=w2n(table_address account) ->w2n bs<=w2n(table_address storage) ->
has_word s(strlit "msg")msg ->evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
has_word sys(strlit "target")operand ->gas_cell s msg 104=Word operand ->
((exists hp acc,cell_nat s child 64<3000 /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\child_access_rows t hp child acc storage /\child_message_links t child msg /\active_message_tables t bs pl rows n bo arr tx log builder msg fence first) \/exists post hp acc,lookup_handles post bs pl rows n bo arr tx log builder msg fence first /\child_access_rows post hp child acc storage /\child_message_links post child msg /\reached process_child_tail s prepared post /\evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\active_child post child /\(placed_stack post child /\gas_cell post child 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell post rec 16=Word(n2w 0))) /\gas_cell post msg 32=gas_cell s msg 32 /\dispatch_startup_fields s post child msg /\(gas_cell post msg 168=Word(n2w 1) \/memory post operand=memory s operand) /\active_message_tables post bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Msg Run Target Operand.
assert(AtPrep:reached QG.entry_call start preparation s).
{ eapply reached_child;[eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Sys Child)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(U0:unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P0:saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
assert(Ts:lower<=clock s)by(pose proof(reached_return_time _ _ _ _ Child);pose proof(evaluate_clock _ _ _ _ Run);rewrite Run in *;cbn[snd]in *;lia).
destruct(initialized_empty_preparation_stack input ctxt s0 k lower s D U0 P0 AtPrep Ts)as(c & rec & _ & LowRec & GapRec & (A & CurRec & _ & Stack) & Zero).
pose proof(proj1(proj2 Layout))as V;unfold active_child in A,V;rewrite V in A;injection A as <-.
destruct(metered_child_startup_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage D Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run Target Operand Stack)as(raised & finish & hpf & acc & Rejected & Ifin & Rf & Lf & G & Exit & J & Ev & Df & Bf & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root.
destruct raised.
- left;destruct Exit as(h & last & At & Frame & Handler & End & Names & Snap).
assert(Eh:active_child h child)by(change(active_child(state_frame h)child);now rewrite Frame).
assert(Gh:active_message_tables h bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame h)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(Mh:has_word h(strlit "msg")msg)by(unfold has_word;rewrite Names;exact Msg).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Child At))as Tc;rewrite Handler in Tc;cbn[snd]in Tc;pose proof(evaluate_clock _ _ _ _ Handler)as Th.
pose proof(matched_handler_tables start h last lower child bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) (ValWord child) M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root At) ltac:(lia) (proj1 Layout) Eh Mh (Snap J) (or_intror(conj eq_refl eq_refl)) Gh Handler)as Final.
destruct(matched_handler_child_rows start h last lower child bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) (ValWord child) pl rows n bo arr log builder hpf acc storage M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root At) ltac:(lia) (proj1 Layout) Eh Mh (Snap J) (or_intror(conj eq_refl eq_refl)) Gh Handler (fun _ _ I=>I) (child_access_rows_frame finish h _ _ _ _ Frame Rf)(child_message_links_frame finish h _ _ (f_equal (@memory _ _)Frame)Lf))as(hp & Rz & Lz).
pose proof(lookup_handles_data finish h bs pl rows n bo arr tx log builder msg fence first Ifin (f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))as Ih.
pose proof(matched_handler_lookup_handles start h last lower child bs pl rows n bo arr tx log builder msg fence first (ValWord child) M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root At) ltac:(lia) (proj1 Layout) Eh Mh (Snap J) Ih Gh Handler)as Il.
exists hp,acc;split;[exact(Rejected eq_refl)|];split;[exact(lookup_handles_data last t bs pl rows n bo arr tx log builder msg fence first Il (f_equal (@memory_globals _) End)(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End))|];split;[exact(child_access_rows_frame last t _ _ _ _ End Rz)|split;[exact(child_message_links_frame last t _ _ (f_equal (@memory _ _)End)Lz)|]].
change(active_message_tables(state_frame t)bs pl rows n bo arr tx log builder msg fence first);now rewrite End.
- right;destruct Exit as(post & At & Eq & Tail);exists post,hpf,acc;split;[eapply(lookup_handles_data finish);[exact Ifin|exact Eq|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At)]|];split;[apply(child_rows_data finish post);[exact(f_equal fst Eq)|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Rf]|split;[exact(child_message_links_frame finish post _ _ (f_equal fst Eq)Lf)|]];split;[exact At|split;[exact Tail|split]].
+ unfold active_child;rewrite(f_equal snd Eq:globals post=globals finish);exact Ev.
+ split.
{ destruct(proj1(Fields eq_refl))as(Ps & Hs & Keep).
split;[exact(placed_stack_same_data finish post child Eq Ps)|split;[rewrite(height_same_data finish post child Eq),Hs;exact Zero|]].
destruct(initialized_preparation_root_kind input ctxt s0 k s D AtPrep)as(saved & Current & Tag);rewrite CurRec in Current;injection Current as <-.
destruct(Keep rec CurRec LowRec GapRec)as(Cf & Tf);exists rec;unfold gas_cell in *;rewrite(f_equal fst Eq:memory post=memory finish),(f_equal snd Eq:globals post=globals finish);exact(conj Cf(eq_trans Tf Tag)). }
split;[exact(eq_trans (f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Eq)) (proj1(proj2(Fields eq_refl))))|].
destruct(proj2(proj2(Fields eq_refl)))as(F & Choice);split.
* unfold dispatch_startup_fields,gas_cell in *;rewrite(f_equal fst Eq:memory post=memory finish);exact F.
* split;[unfold gas_cell in *;rewrite(f_equal fst Eq:memory post=memory finish);exact Choice|].
apply(owned_message_same_data finish post bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ H=>H) G Eq).
-- rewrite Df,(proj2(path_mapped _ _ _ _ M Root)),(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)));reflexivity.
-- rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End QdlA.

Module QcSC.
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
Import Qcn QeW QbK Qaj QY QN QT.
Open Scope N_scope.
Import QgT.
Local Opaque evaluate guest_table.
Lemma singleton_store_reads (dst:word 64) (w:word_lab 64) dm m m':
mem_stores dst [w] dm m=Some m' ->m' dst=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[|discriminate].
intros [= <-];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma singleton_store_domain (dst:word 64) (w:word_lab 64) dm m m':
mem_stores dst [w] dm m=Some m' ->dm dst.
Proof. cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[intros;assumption|discriminate]. Qed.
Lemma snapshot_matches_journal {F} (s t:state 64 F) rec:
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(snapshot_prefix,s)=(None,t) ->
memaddrs s(rec+n2w 24)%w /\ exists w,gas_cell t rec 24=panSem.Word w /\FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP option.OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_locals dec_clock globals] in E.
change (globals(dec_clock s)) with (globals s) in E.
destruct(FLOOKUP(globals s)(strlit "journal_n")) as [v|] eqn:V;[|discriminate E].
destruct(_<=?_) eqn:Size;[|discriminate E].
destruct(_ && _)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as [Shape _];apply bool_decide_spec in Shape;destruct v as [atom|fields|nm fields];try discriminate Shape.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn snapshot_store) in E.
cbn [snapshot_store evaluate_body] in E.
match type of E with context[eval ?u (gas_addr _ _)]=>rewrite(gas_address_eval u _ _ 24 Cur) in E end.
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn [ValWord flatten] in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem) as [m|] eqn:Store end;[|discriminate E].
rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;injection E as <-.
split;[exact(singleton_store_domain _ _ _ _ _ Store)|].
destruct atom as[w];exists w;split;[|exact V].
change(m (rec+n2w 24)%w=panSem.Word w).
exact(singleton_store_reads _ _ _ _ _ Store).
Qed.

Import QaA QZ Qbu Qb6 QaL QaR Qag.
Theorem snapshot_at_start {F} (s u:state 64 F) rec:
code s=guest_table -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path (before_call "frame_start") process_launch_tail u prepared s ->
memaddrs s(rec+n2w 24)%w /\ exists w,gas_cell u rec 24=panSem.Word w /\ FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur Path;destruct(before_mark_state _ _ _ _ _ Path) as(t & E & Data).
destruct(snapshot_matches_journal _ _ _ C Cur E) as(Dom & w & At & Key);split;[exact Dom|].
pose proof(f_equal fst Data:memory t=memory u)as Mt.
pose proof(f_equal snd Data:globals t=globals u)as Gt.
exists w;split.
- exact(eq_trans(eq_sym(f_equal(fun m=>m (rec+n2w 24)%w) Mt)) At).
- exact(eq_trans(eq_sym(f_equal(fun g=>FLOOKUP g (strlit "journal_n")) Gt)) Key).
Qed.
End QcSC.

Module QdlB.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import QBv QfA Q2K ProtectedGlobal Qah Qqj Qa0c QU Qab Qae Qad QuC Qaw Qaj QQ.
Import Parameters.

Import Qjt Qa1m QaXm QaT QaYD Qbm3 QfA Qex.
Import QcSC QgT Qb6 QaL QaA Qcn QaR Qbu QbDu Qbec Qoz Qpj QeN.
Import alignment.
Lemma snapshot_kind_at_start {F}(s u:state 64 F) rec:
code s=guest_table -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path (before_call "frame_start") process_launch_tail u prepared s ->
gas_cell u rec 16=gas_cell s rec 16.
Proof.
intros C Cur Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & E & Data).
destruct(snapshot_effect _ _ _ C Cur E)as(_ & W).
unfold gas_cell;pose proof(f_equal fst Data:memory t=memory u)as Mt;rewrite <-Mt.
apply W;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate.
Qed.
Lemma matched_root_fields {F}(s:state 64 F) child rec:
mapped s ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
memaddrs s(rec+n2w 24)%w ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell s rec 16=panSem.Word(n2w 0) ->journal_matches s rec ->unmodified_root s.
Proof.
intros M Fr Low Gap Dom Cur Kind (w & At & Key).
assert(Al:aligned 3 (rec+n2w 24)%w=true)by(apply mapped_word_aligned;rewrite <-(proj2 M);exact Dom).
apply aligned_iff in Al;change(w2n(rec+n2w 24)%w mod 8=0)in Al;rewrite frame_slot_offset in Al by(pose proof(w2n_lt child);lia).
assert(FrR:frame_record rec).
{ destruct Fr as(Base & Top & Alg);unfold frame_record;split;[exact Low|split;[lia|]];apply aligned_iff;change(w2n rec mod 8=0);lia. }
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ rec 16 Cur) (scalar_frame_access s rec 16 M FrR ltac:(lia) eq_refl) Kind)as K.
change(eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)))in K.
split;[unfold kind_test;cbn[eval];rewrite K;reflexivity|right;exists w;split;[exact(read_stored_scalar s _ _ _ (gas_address_eval s _ rec 24 Cur) Dom At)|exact Key]].
Qed.
End QdlB.

Module QcmZ.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import QBv QfA Q2K ProtectedGlobal Qah Qqj Qa0c QU Qab Qae Qad QuC Qaw Qaj QQ.
Import Parameters.

Import QdP Qjt QvO QaK.
Import Qct QgT Qcn Qb6 Qbu QaR QaL QaA.
Import Qb39.
Lemma snapshot_height {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev 16=gas_cell s ev 16.
Proof.
intros C Fr Gap R Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect s last rec C R Snap)as(_ & Keep);rewrite(height_same_data last u ev(eq_sym Same));unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcmZ.

Module QcSD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QczQ Qc4 Qb0 Qjr Qgh Qc5 QY QT QU Qqq QcR Q2K Qb4 Qap QZ QbM Qaq Qbg QaK Qak QaO QdlA Qmn QbS QVs Qef QaL QGn QQ QaR QcwX Qa6 QRZ QjA Qab Qai QsR QckL QbDu Qb39 Qct QfA Qaf QJ QaY Qac Qag Qvd Qoz Qcn QeO Qaa QaH QN QakO QcSC QSI QdlB Qajt QcmZ QaVq Qajd QG QbD QhV QbB Qjt Qad Qd1 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem beacon_tables_at_entry input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\journal_output_state first bo arr(n2w 0) /\forall fin result,
evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return result),fin) ->lower<=clock fin ->
exists after last frame msg before returned out tx log builder fence first_tab,
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\reached (function_body guestFn_process_unchecked_system_transaction)first process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(exists launch en mid rv head done_ ret ptr,
reached process_child_tail after process_launch_tail launch /\sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\
active_message_tables launch bs pl rows n bo arr tx log builder msg fence first_tab /\gas_cell launch frame 112=Word msg /\gas_cell launch msg 136=Word(n2w 0) /\
(gas_cell launch msg 168=Word(n2w 1) \/gas_cell launch msg 104=Word ptr) /\
reached process_launch_tail launch(function_body guestFn_frame_start)en /\evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail launch driver head /\state_frame head=state_frame mid /\evaluate(driver,head)=(Some(panSem.Return ret),done_) /\state_frame last=state_frame done_ /\(exists fee n,(fee=0 \/fee=100 \/fee=3000) /\spendable head frame+fee<=30000000 /\reflected_potential 1 head=Some n /\n+fee<=30000002) /\
lookup_handles head bs pl rows n bo arr tx log builder msg fence first_tab /\(exists rec acc store,frame_record frame /\scratchStart<=w2n rec /\w2n rec+104<=w2n frame /\startup_stack head frame rec /\linked_driver_memory head bs pl rows n bo arr tx log builder msg fence first_tab frame acc store) /\gas_cell head frame 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\journal_matches head rec) /\unmodified_root head /\gas_cell head frame 112=Word msg /\gas_cell head msg 32=Word ptr /\live_driver_tables head bs pl rows n bo arr tx log builder msg fence first_tab) /\
reached (function_body guestFn_process_unchecked_system_transaction)first system_incorporate_then_mark before /\has_word before(strlit "out")out /\state_frame before=state_frame returned.
Proof.
intros D start At Entry Frame Cut U P.
destruct(beacon_rows_at_entry input ctxt s0 k b first lower D At Entry Frame Cut U P)
as(bo & arr & pl & rows & n & bs & Input & Journal & Rows).
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret SysRun Ord.
destruct(Rows fin ret SysRun Ord)as(after & last & frame & msg & te & before & returned & out & tx & log & builder & operand & InitialGas & (rc0 & fee & Fee & Credit) & Target & CodeAtOpen & Test & Site & Run & (Ch & Name) & Layout & Packet & Link & Empty & (Order & Floor) & Block & (fence & first_tab & G & Ix & hp0 & other & Hp & Linked & Links & (a & btab & Both & LA & LB) & Sa & Sb) & (Inputs & Handle) & Inc).
assert(Tm:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,first))))by(rewrite SysRun;cbn;lia).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as B.
exists after,last,frame,msg,before,returned,out,tx,log,builder,fence,first_tab;split;[exact(conj Order Floor)|];split;[exact Site|split;[exact Run|split;[|exact Inc]]].
destruct(metered_child_continuation_height input ctxt s0 k first after last lower frame msg te bs pl rows n bo arr tx log builder fence first_tab operand hp0 a btab D B Site U P Tm Layout Link Empty Inputs Ix G Order Floor Handle Both Links LA LB Name Run Target CodeAtOpen)as[(hp & acc & Insufficient & Il & Rf & Lf & Early)|(post & hpost & acc & Ip & Rpost & Lpost & Ready & Done & Ev & (Placed & PostHeight & saved & SavedCur & SavedKind) & Recipient32 & Fields & PostWord & Group)];[unfold cell_nat in Insufficient;rewrite InitialGas in Insufficient;vm_compute in Insufficient;discriminate|].
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & launch_exit & Path & Go & _ & End).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ End)as(z & Back & Final);rewrite Done in Back;injection Back as <-.
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p aa f args body ls sh Pair R Here Enter T Aren;exact(U p aa f args body ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag aa sp fp R T;exact(P tag aa sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ B Site)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Ra Ready)as Rp;pose proof(reached_trans _ _ _ _ _ _ Ra Go)as Ru.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Site Go))as Tu;rewrite End in Tu;cbn[snd]in Tu.
pose proof(evaluate_clock _ _ _ _ End)as Tu0;pose proof(path_clock_bound _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared post)))as Tp.
destruct(snapshot_launch_tables input ctxt s0 k lower post u bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Rp ltac:(lia) Path Group)as(Gl & Gu).
assert(Eu:active_child u frame)by(unfold active_child;now rewrite Gl).
destruct(initialized_launch_record input ctxt s0 k lower u frame D U' P' Ru ltac:(lia) Eu)as(rec & Fr & Cur & Low & Gap).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mstart:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
destruct(snapshot_child_rows post u bs pl rows n bo arr tx log builder msg fence first_tab frame hpost acc btab rec (seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Group) Rpost Lpost ltac:(now rewrite(proj2(path_mapped _ _ _ _ Mstart Ru)),(proj2(path_mapped _ _ _ _ Mstart Rp))) ltac:(rewrite (Qbg.reached_byte_order _ _ _ _ Ru),(Qbg.reached_byte_order _ _ _ _ Rp);reflexivity) (path_code _ _ Cs _ _ Rp) Gl Cur Fr Low Gap Path)as(hu & RuRows & Lu).
destruct(snapshot_startup_fields after post u frame msg rec (path_code _ _ Cs _ _ Rp) Gl Fr Cur Low Gap (proj1 Empty) Path Fields)as(L & F & A).
destruct Inputs as(ptr & Base & Fit & To & Target32 & CodeAt & _);rewrite CodeAt in CodeAtOpen;injection CodeAtOpen as <-.
destruct(launch_driver_table_path input ctxt s0 k lower u launch_exit frame bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Ru ltac:(lia) Eu Gu End)
as(en & mid & rv & head & done_ & result & StartAt & EntryFrame & Started & Head & HeadFrame & Drive & ExitFrame & StartTables).
assert(Choice:gas_cell u msg 168=Word(n2w 1) \/gas_cell u msg 104=Word ptr)by(now rewrite To in A).
exists u,en,mid,rv,head,done_,result,ptr;split;[exact Go|split;[exact Base|split;[exact Fit|split;[exact Gu|split;[exact L|split;[exact F|split;[exact Choice|split;[exact StartAt|split;[exact Started|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[exact(eq_trans Final ExitFrame)|]]]]]]]]]]]]].
pose proof(w2n_lt frame)as Fr64.
pose proof(snapshot_heap_words post u rec (path_code _ _ Cs _ _ Rp) Gl Cur Low ltac:(lia) Path)as HeapWord.
assert(Try:gas_cell u msg 168=Word(n2w 1) \/installed_index_miss u ptr).
{ destruct PostWord as[Off|Preserved].
- left;unfold gas_cell;rewrite HeapWord;[exact Off|rewrite frame_slot_offset;pose proof(proj1 Empty);change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia].
- right;apply(Test process_launch_tail u Ru);rewrite HeapWord;[exact Preserved|].
pose proof Gu as(hp & old & fresh & warm & _ & _ & Hi & Bf & Tf & Mf & Top & Hfirst & _);change(w2n heap_limit)with scratchStart in Hi;lia. }
assert(Q:quiet_system_message u frame).
{ destruct Choice as[Disabled|Address].
- destruct(gas_cell u msg 104)as[code]eqn:Code;exists msg,code;auto 8.
- exists msg,ptr;split;[exact L|split;[exact F|split;[exact Address|destruct Try;auto]]]. }
assert(EmptyPost:empty_word post)by exact(installed_frame_words input ctxt s0 k _ _ post(strlit "evm_empty") D Rp ltac:(cbn;auto)).
assert(Cpost:FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gl.
destruct(Credit post (reached_trans _ _ _ _ _ _ Site Ready))as(RootCredit & Balance).
pose proof(proj1(proj2 RootCredit))as Cr;rewrite Cpost in Cr;injection Cr as <-.
pose proof(installed_frame_words input ctxt s0 k _ _ u(strlit "evm_empty") D Ru ltac:(cbn;auto))as EmptyU.
destruct(prepared_quiet_driver_credit post u en mid head frame rec rv fee (path_mapped _ _ _ _ Mstart Rp) EmptyU (path_mapped _ _ _ _ Mstart Ru) Fr Gap RootCredit Balance Path Q EntryFrame Started HeadFrame)as(_ & Budget & v & Meter & Max).
split;[exists fee,v;exact(conj Fee(conj Budget(conj Meter Max)))|].
pose proof(snapshot_stack post u frame rec (path_code _ _ Cs _ _ Rp) Fr Gap (conj Ev(conj Cpost(conj EmptyPost Placed))) Path)as StackU.
assert(Map:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite EntryFrame;exact(path_mapped _ _ _ _ Map Ru)).
assert(Se:startup_stack en frame rec)by(change(startup_stack(state_frame en)frame rec);now rewrite EntryFrame).
assert(Qe:quiet_system_message en frame)by(change(quiet_system_message(state_frame en)frame);now rewrite EntryFrame).
pose proof(quiet_start_stack en mid frame rec rv Me Fr Gap Se Qe Started)as Sm.
assert(Sh:startup_stack head frame rec)by(change(startup_stack(state_frame head)frame rec);now rewrite HeadFrame).
assert(Ge:active_message_tables en bs pl rows n bo arr tx log builder msg fence first_tab)by(change(active_message_tables(state_frame en)bs pl rows n bo arr tx log builder msg fence first_tab);now rewrite EntryFrame).
pose proof Group as(hp & _ & _ & _ & HpostIx & Al & Hi & _).
assert(Pu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Gl;exact HpostIx).
destruct(message_output_handles post u bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ip Group HpostIx Pu Al (conj(N.le_refl _)Hi) ltac:(now rewrite Gl) ltac:(now rewrite Gl) ltac:(now rewrite(proj2(path_mapped _ _ _ _ Map Ru)),(proj2(path_mapped _ _ _ _ Map Rp))) ltac:(now rewrite (Qbg.reached_byte_order _ _ _ _ Ru),(Qbg.reached_byte_order _ _ _ _ Rp)) ltac:(intros addr Lb _;apply HeapWord;change(w2n hp<=scratchStart)in Hi;lia))as(_ & Iu).
pose proof(lookup_handles_data u en bs pl rows n bo arr tx log builder msg fence first_tab Iu (f_equal (@memory_globals _) EntryFrame)(f_equal (@memaddrs _ _) EntryFrame)(f_equal (@be _ _) EntryFrame))as Ie.
pose proof(snapshot_height post u frame rec (path_code _ _ Cs _ _ Rp) Fr Gap Cpost Path)as SnapHeight.
assert(StartHeight:gas_cell en frame 16=Word(n2w 0))by(change(gas_cell(state_frame en)frame 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans SnapHeight PostHeight)).
pose proof(quiet_start_height en mid frame rec rv Me Fr Gap Se Qe Started)as MidHeight.
assert(HeadHeight:gas_cell head frame 16=Word(n2w 0))by(change(gas_cell(state_frame head)frame 16=Word(n2w 0));rewrite HeadFrame;exact(eq_trans MidHeight StartHeight)).
destruct Se as(Een & Cen & Ben & Pen).
destruct(quiet_start_child_rows en mid bs pl rows n bo arr tx log builder msg fence first_tab frame hu acc btab rec rv (seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Ge) (child_access_rows_frame u en _ _ _ _ EntryFrame RuRows)(child_message_links_frame u en _ _ (f_equal (@memory _ _)EntryFrame)Lu) Me Ben Een Cen Fr Low Gap Qe Started)as(hm & Rmid & Lmid).
destruct(quiet_start_table_words en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started)as(Keys & Keep).
assert(Pen0:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);now rewrite EntryFrame).
assert(Pm:heap_ptr_at mid hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Pen0).
pose proof(evaluate_invariants _ _ _ _ Started)as(Dom & _ & Byte & _).
destruct(message_output_handles en mid bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ie Ge Pen0 Pm Al (conj(N.le_refl _)Hi) (Keys (strlit "bs") ltac:(cbn;auto)) (Keys (strlit "ts") ltac:(cbn;auto)) Dom Byte)as(_ & Im).
{ intros addr H _;pose proof(proj1 Fr)as BaseFr;pose proof(proj1(proj2 Fr))as EndFr;change(w2n frame+280<=2965299200)in EndFr;change(w2n hp<=scratchStart)in Hi;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
split;[exact(lookup_handles_data mid head bs pl rows n bo arr tx log builder msg fence first_tab Im (f_equal (@memory_globals _) HeadFrame)(f_equal (@memaddrs _ _) HeadFrame)(f_equal (@be _ _) HeadFrame))|].
split.
{ exists rec,acc,btab;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Sh|]]]].
split;[exact(seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ (StartTables Q))|split;[exists hm;exact(child_access_rows_frame mid head _ _ _ _ HeadFrame Rmid)|exact(child_message_links_frame mid head _ _ (f_equal (@memory _ _)HeadFrame)Lmid)]]. }
split;[exact HeadHeight|].
destruct(snapshot_at_start post u rec (path_code _ _ Cs _ _ Rp) Cpost Path)as(D24 & Ju).
assert(Jh:journal_matches head rec).
{
assert(Je:journal_matches en rec)by(change(journal_matches(state_frame en)rec);now rewrite EntryFrame).
pose proof(quiet_start_matches en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started Je)as Jm.
change(journal_matches(state_frame head)rec);now rewrite HeadFrame. }
split;[exists rec;exact(conj(proj1(proj2 Sh))Jh)|split].
{ rewrite Cpost in SavedCur;injection SavedCur as <-.
pose proof(snapshot_kind_at_start post u rec (path_code _ _ Cs _ _ Rp) Cpost Path)as Ku.
assert(Ke:gas_cell en rec 16=Word(n2w 0))by(change(gas_cell(state_frame en)rec 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans Ku SavedKind)).
assert(Km:gas_cell mid rec 16=Word(n2w 0)).
{ unfold gas_cell in *;rewrite Keep;[exact Ke|].
pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top.
split;[intros i Mem|];intro Bad;apply(f_equal w2n)in Bad.
- assert(i<=192)by(repeat destruct Mem as[<-|Mem];try contradiction;lia);rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mh:mapped head)by(change(mapped(state_frame head));rewrite HeadFrame;exact(mapped_preserved _ _ _ _ Started Me)).
apply(matched_root_fields head frame rec Mh Fr Low Gap).
- rewrite(proj2 Mh),<-(proj2(path_mapped _ _ _ _ Map Rp));exact D24.
- exact(proj1(proj2 Sh)).
- change(gas_cell(state_frame head)rec 16=Word(n2w 0));now rewrite HeadFrame.
- exact Jh. }
assert(TopFrame:w2n frame+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(MsgBound:w2n msg+176<=scratchStart).
{ destruct Group as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & Fm & Ft & _).
change(w2n hh<=scratchStart)in Limit;lia. }
assert(A32:w2n(msg+n2w 32)%w=w2n msg+32)by(apply frame_slot_offset;change scratchStart with 2952790016 in MsgBound;change(dimword 64)with 18446744073709551616;lia).
assert(B32:gas_cell u msg 32=Word ptr)by(unfold gas_cell;rewrite HeapWord by lia;exact(eq_trans Recipient32 Target32)).
assert(Two:gas_cell head frame 112=Word msg /\gas_cell head msg 32=Word ptr).
{ change(gas_cell(state_frame head)frame 112=Word msg /\gas_cell(state_frame head)msg 32=Word ptr);rewrite HeadFrame;change(gas_cell mid frame 112=Word msg /\gas_cell mid msg 32=Word ptr).
assert(LiveEn:gas_cell en frame 112=Word msg /\gas_cell en msg 32=Word ptr)by(change(gas_cell(state_frame en)frame 112=Word msg /\gas_cell(state_frame en)msg 32=Word ptr);rewrite EntryFrame;exact(conj L B32)).
unfold gas_cell;rewrite !Keep;[exact LiveEn| |];split.
- intros i I Bad;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia).
apply(f_equal w2n)in Bad;rewrite A32,frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite A32,frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Bad;assert(i<=192 /\ i<>112)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(proj1 Two)|split;[exact(proj2 Two)|]].
destruct Sh as(Eh & CurHead & Bh & Ph);exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]];exact(conj Eh(conj CurHead(conj Bh(conj Ph(StartTables Q))))).
Qed.
End QcSD.

Module QdlC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcSz QcSD QG Qb0 QaR Qai Qac QJ Qaf Qaa QN QT QbD.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem beacon_head_operands input ctxt s0 k b sys fin rv lower bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->exists head,reached body sys driver head /\beacon_initial_operands head bs.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(beacon_tables_at_entry input ctxt s0 k b sys lower D Beacon System Frame Time U P)
as(bo & arr & pl & rows & n & bs1 & (_ & B & _) & _ & Run).
assert(E:globals sys=globals b)by exact(f_equal (@globals 64 _)Frame).
rewrite <-E,Bs in B;injection B as <-.
destruct(Run fin rv Exec Cut)
as(after & last & ev & msg & before & returned & out & tx & log & builder & fence & tab & (Order & Front) & Site & Child & Branch & Inc).
destruct Branch as(launch & en & mid & r & h & done_ & ret & target & Path & Base & End & _ & _ & _ & _ & _ & _ & Head & _ & _ & _ & _ & Ix & (rec & acc & store & Fr & Low & Gap & Stack & _) & Zero & _ & _ & Ptr & To & _).
exists h;split;[exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Head))|].
pose proof Ix as(((hp & _ & _ & _ & _ & _ & Max & _ & _ & _ & Room & Tab & _) & _) & _).
assert(Fit:w2n msg+40<=scratchStart)by(change(w2n hp<=scratchStart)in Max;clear -Max Room Tab;lia).
exists ev,rec,msg,target,pl,rows,n,bo,arr,tx,log,builder,fence,tab.
refine(conj Fr(conj Low(conj Gap(conj Fit(conj Ptr(conj To(conj _(conj _(conj Order(conj Front(conj(conj Stack Ix)_))))))))))).
- change(2701131776<=w2n target)in Base;lia.
- lia.
- unfold cell_nat;rewrite Zero;reflexivity.
Qed.
End QdlC.

Module QbMH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qik Qcx QdlC Qr8 Q9s Qb0 Qas QY QT Qah QaK QQ QaR Qab Qai Qql Qaf QJ Qc9 Qac Qaa QaH QN Qam QG QSY Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Definition root_fields {F}(head s:state 64 F)msg:=
(forall ev,active_child s ev ->gas_cell s ev 112=panSem.Word msg) /\
gas_cell s msg 32=gas_cell head msg 32.

Theorem beacon_root_target input ctxt s0 k b sys fin rv lower bs head msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
reached body sys driver head ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
exists target,gas_cell head msg 32=panSem.Word target /\ w2n target+20<=w2n bs /\ w2n msg+40<=scratchStart.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut At Slot.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(beacon_head_operands input ctxt s0 k b sys fin rv lower bs D Beacon System Frame Bs U P Exec Cut)as(h & Reach & Data).
assert(h=head)by exact(unique_system_driver sys h head (path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Beacon System)) Reach At);subst h.
destruct Data as(ev & rec & cm & target & pl & rows & n & bo & arr & tx & log & builder & fence & tab &
_ & _ & _ & Fit & Ptr & To & _ & End & _ & _ & (Stack & _) & _).
rewrite(Slot ev(proj1 Stack))in Ptr;injection Ptr as <-.
exists target;auto.
Qed.

Import HostMemory.
Section Root.
Variables head s:state 64 HostMemory.HostMemory.
Variables bs msg target:word 64.
Hypotheses (To:gas_cell head msg 32=panSem.Word target)(End:w2n target+20<=w2n bs)(Fit:w2n msg+40<=scratchStart).
Lemma root_self_ready tx:root_fields head s msg ->selfbalance_ready s bs tx.
Proof.
intros(Link & Same)ev A;exists msg,target;split;[exact Fit|split;[exact(Link ev A)|]].
split;[rewrite Same;exact To|now left].
Qed.






End Root.


 
Definition target_change (head x:state 64 HostMemory.HostMemory)msg:=
(exists ev,active_child x ev /\gas_cell x ev 112<>panSem.Word msg) \/
gas_cell x msg 32<>gas_cell head msg 32.

Lemma unchanged_target (head x:state 64 HostMemory.HostMemory)msg:
~target_change head x msg ->root_fields head x msg.
Proof.
intros No;split.
- intros ev Active;apply NNPP;intro Bad;apply No;left;exists ev;auto.
- apply NNPP;intro Bad;apply No;now right.
Qed.
End QbMH.

Module Qcm0.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import QLQ Q9L QbMH QY Qcg QaK Qq1 Qlz Qa2 QaH Qar QaJ Qad Qbe Qxt QaS Qb2.
Open Scope N_scope.

Definition unlinked_mark {F}(s:state 64 F)tx:Prop:=
exists spec hp row,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
heap_ptr_at s hp /\represents_block_row s tx spec row /\reusable_instance_ready s hp row /\
~root_known_empty s(table_address row) /\~linked_or_empty s row.

Lemma missing_mark {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
~remaining_links s tx ->unlinked_mark s tx.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Missing.
assert(Find:forall spec,(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) ->
~linked_transaction_field s tx spec ->unlinked_mark s tx).
{ intros spec Kind No.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & row & post & Eq & Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group row InRow))as Ready.
assert(Bad:~linked_or_empty s row).
{ intro Linked;apply No;exists hp,row;exact(conj Ptr(conj(proj2(proj1 Binding))(conj Ready Linked))). }
exists spec,hp,row;exact(conj Kind(conj Ptr(conj Binding(conj Ready(conj(fun E=>Bad(or_introl E))Bad))))). }
destruct(classic(linked_transaction_field s tx(Build_record_table 24 52 56 32)))as[H|H].
- exact(Find _ (or_intror eq_refl)(fun K=>Missing(conj H K))).
- exact(Find _ (or_introl eq_refl) H).
Qed.

Lemma root_target_location (head s:state 64 HostMemory.HostMemory) ev msg bs dst:
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
~target_change head s msg ->active_child s ev ->target_location s ev msg bs.
Proof.
intros To End Same Active.
destruct(unchanged_target head s msg Same)as(Ptr & Field).
exists msg,dst;refine(conj(Ptr ev Active)(conj(eq_trans Field To)(conj _ (or_introl eq_refl)))).
left;lia.
Qed.
End Qcm0.

Module QaIN.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import QLQ Q9L QbMH QY Qcg QaK Qq1 Qlz Qa2 QaH Qar QaJ Qad Qbe Qxt QaS Qb2.
Import Qcm0 QbL Qam Qd4 Qb1 QdF QbF Qbf QaR QbA.
Import Qag.
Open Scope N_scope.
Local Opaque evaluate.

Lemma mark_links_data {F}(x y:state 64 F) tx:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
remaining_links x tx ->remaining_links y tx.
Proof.
intros D M B (St & Cr);split;[exact(linked_transaction_field_data x y tx _ D M B St)|exact(linked_transaction_field_data x y tx _ D M B Cr)].
Qed.

Definition mark_damage {F}(x y:state 64 F) tx:Prop:=
exists spec hp row stop broken,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
heap_ptr_at x hp /\gas_cell x tx(record_offset spec)=panSem.Word(table_address row) /\truncate_row x hp row /\
heap_ptr_at y stop /\represents_block_row y tx spec broken /\reusable_instance_ready y stop broken /\
~root_known_empty y(table_address broken) /\~linked_or_empty y broken /\
(gas_cell y tx(record_offset spec)<>gas_cell x tx(record_offset spec) \/
exists b len a,instance_segments row b len /\contained_word b len a /\memory y a<>memory x a).

Lemma locate_mark_damage {F}(x y:state 64 F)tx:
remaining_links x tx ->unlinked_mark y tx ->memaddrs y=memaddrs x ->be y=be x ->mark_damage x y tx.
Proof.
intros(St & Cr)(spec & stop & broken & Kind & End & Binding & Ready & Pop & Bad) Dom Byte.
assert(Old:linked_transaction_field x tx spec)by(destruct Kind as[->| ->];assumption).
destruct Old as(hp & row & H & Slot & Tr).
exists spec,hp,row,stop,broken;repeat first[assumption|split].
apply NNPP;intro None;apply Bad.
assert(Still:truncate_row y hp row).
{ refine(truncate_row_segments x y hp row Tr Dom Byte _).
intros b len a Seg Cell;apply NNPP;intro Diff;apply None;right;exists b,len,a;auto. }
assert(Same:gas_cell y tx(record_offset spec)=gas_cell x tx(record_offset spec))by(apply NNPP;intro Diff;apply None;now left).
rewrite Slot in Same.
pose proof(proj2(proj1 Binding))as Field;rewrite Same in Field;injection Field as Eq.
rewrite <-(reusable_address_unique y hp stop row broken(proj1 Still)Ready Eq);exact(proj2 Still).
Qed.

Section Trace.
Context {F:Type}(head:state 64 F)(tx:word 64).
Definition mark_loss (Filter:state 64 F->state 64 F->Prop) cut (C G:state 64 F->Prop):Prop:=
exists x y,Qb1.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
remaining_links (dec_clock x) tx /\~remaining_links y tx /\mark_damage (dec_clock x) y tx /\Filter (dec_clock x) y.



End Trace.
End QaIN.

Module QFM.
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
Import QaIN QLQ QY QaH0 QnR QZ Qac Qag QbL Qbh QaH QN Qam Qar QaJ Qad Qbe Qxt QaS Qd4 Qb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




 
Definition call_records {F}(s t:state 64 F) tx msg:Prop:=
gas_cell t msg 32=gas_cell s msg 32 /\(remaining_links s tx ->remaining_links t tx).

Lemma call_records_trans {F}(s u t:state 64 F)tx msg:
call_records s u tx msg ->call_records u t tx msg ->call_records s t tx msg.
Proof. intros(A & B)(C & D);exact(conj(eq_trans C A)(fun H=>D(B H))). Qed.

Lemma call_records_frame {F}(s t:state 64 F)tx msg:
state_frame t=state_frame s ->call_records s t tx msg.
Proof.
intros E;split;[exact(f_equal(fun x=>gas_cell x msg 32)E)|].
exact(mark_links_data s t tx(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)).
Qed.

Definition call_mark (spec:record_table):Prop:=
spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8.

Lemma call_records_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->
gas_cell t msg 32=gas_cell s msg 32 ->
(forall spec,call_mark spec ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,heap_ptr_at s hp ->
gas_cell s tx(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Dom Byte Field Slots Keep.
assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(h & r & H & Slot & Tr).
pose proof(truncate_row_segments s t h r Tr Dom Byte (Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite (Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(reusable_address_unique t h top r q (proj1 Post) Ready Same)as Id;subst q.
exists top,r;split;[exact Ptr|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 Post)))]. }
split;[exact Field|intros(A & B);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) B))].
Qed.

Lemma call_records_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _) R Ptr Dom Byte Keep.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 G q I)) Same)as Id;subst q.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.
End QFM.

Module QaAN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import finite_map.
Import QbW QT Qho QdT QQ QaP Qg4 Qad QanB Qae.
Open Scope N_scope.
Import Parameters.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation append:=(function_body guestFn_log_append).
Theorem transfer_log_frontier {F}(s t:state 64 F)b hp ret:
List.In b [emitter;append] ->mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(b,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros In M Ptr Al Limit E;pose proof ProofBatch0081.QanB.log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena & Keys).
assert(Frontier:@credit_effect(allocated_through(w2n hp))F b).
{ refine(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env(allocated_through(w2n hp))F)
(@extend_credit_env (allocated_through(w2n hp))(unrelated_heap_floor(w2n hp))F) ProofBatch0081.QanB.helpers allocator_only (allocator_heap_floor(w2n hp))). }
assert(Alignment:@credit_effect aligned_heap_global F b).
{ refine(credit_check_sound _ unrelated_heap_alignment _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) ProofBatch0081.QanB.helpers allocator_only allocator_aligned_heap). }
destruct(Frontier s t _ M (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) E Logic.I)as(top & End & Span).
destruct(Alignment s t _ M (ex_intro _ hp(conj Ptr Al)) E Logic.I)as(w & W & Alw);rewrite End in W;injection W as <-.
exists top;auto.
Qed.
End QaAN.

Module QdlD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHN QBl Qju QjZ QY QT Qah QaXE Qazh Qa9D Qax Qcm QZ Qaq QaK QQ Qt6 Qab QgR Qfq Qaf Qan QJ QN Qa7 QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

 
Lemma emitter_append_protected input ctxt s0 k en ev hp q x args b ls rt y v a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
owned_merge_log en ev (fun p=>p=a \/p=(ev+n2w 88)%w) ->
lreach emitter en q x ->calls_here q(strlit "log_append")args ->
QJ.entry_call x(strlit "log_append")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
memory y a=memory x a.
Proof.
intros D start M Enter Fr Ev H Hi Low Layout Trail Here E Ex.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof(lreach_reached _ _ _ _ Trail)as At.
pose proof(ProofBatch0073.QBl.selected_lexical_site _ _ _ _ ProofBatch0082.QaXE.mark Trail
ltac:(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity))as Sites.
rewrite ProofBatch0082.QaXE.site_list in Sites;destruct Sites as[<-|[]].
pose proof(proj2 Here)as Arg;rewrite <-Arg in E;clear Arg Here args;assert(Here:calls_here ProofBatch0082.Qazh.log_site(strlit "log_append")ProofBatch0082.Qazh.log_args)by(split;reflexivity).
pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0082.Qazh.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0082.Qazh.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0082.Qazh.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:owned_merge_log x ev P).
{ destruct Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/w2n ev<=w2n p).
{ intros p [->| ->];[left;lia|right;rewrite Off;lia]. }
exact(proj2(append_owned_log (set_locals ls(dec_clock x)) y ev entry h v P Mx Fr Ptr (proj2 Bound)
Band (or_intror eq_refl) Px Name Log Ex) a (or_introl eq_refl)).
Qed.
End QdlD.

Module QaxM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qf8 QdlD QBl QjZ QT Q7l QU QaXE Qaq QaK QbS QuT QQ Qt6 Qab QeM Qan QJ Qag QaP QlY Qakx QN Qa7 QG Qad QbDv Qcyw Qcyx QkR Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import finite_map.
Import lemmas.
Import Parameters.
Local Abbreviation append:=(function_body guestFn_log_append).
Import SourceSemantics.

Theorem emitter_older_word input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter_body en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
owned_merge_log en ev (fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(emitter_body,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decl start Map Root Fr Ev H Max Low Layout Run.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Sys:global_word en(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Root);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) Decl ProofBatch0082.QaXE.system_word). }
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y D Prev;unfold P in *;now rewrite(f_equal fst D:memory y=memory x). }
refine(lexical_phrase_check emitter_body en P Same ProofBatch0081.Qakx.leaf ProofBatch0081.Qakx.allows _ _ emitter_body (proj1 ProofBatch0081.Qakx.log_checked) en _ t (lr0 _ _) eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+ exact(ProofBatch0063.QlY.neutral_statement_sound emitter_body en P Same (proj1 M) q Pure).
+ intros x r y At Prior Ex Flow;unfold P in *;rewrite(emitter_store_frame en x y(w2n hp)q r a(proj1 M) Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(fn & K & Eq);apply bool_decide_spec in Eq;subst fn.
pose proof(lreach_code _ _ _ _ (proj1 M)At)as C.
destruct(quiet_call_finishes_as_return x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 ProofBatch0081.Qakx.log_checked)f K)Enter Ex Flow)as(value & ->).
unfold P in *;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct Enter as(vs & _ & L & _);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@arithmetic_functions_sound _ 2 (strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x)) y _ C Ex)).
+ destruct Enter as(vs & _ & L & _);rewrite C in L;exact(f_equal(fun m=>m a)(allocating_call_memory vs b ls rt (dec_clock x)y value L C Ex)).
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ assert(Mark:emitter_data_write q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(proj2(proj2(emitter_write_buffers en x(w2n hp)q(proj1 M) Floor At))Mark)as(data & D & B & High).
pose proof(ProofBatch0073.QBl.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite ProofBatch0081.Qakx.data_site in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter ProofBatch0081.Qakx.encode_decl eq_refl eq_refl)as(out & -> & Ep & Out).
change(has_word x(strlit "data")out)in Ep;unfold has_word in Ep,D;rewrite D in Ep;injection Ep as <-.
apply(proj2(u256_writes (set_locals ls(dec_clock x)) y data value C Out ltac:(pose proof(w2n_lt heap_limit);lia) Ex));left;lia.
+ exact(emitter_append_protected input ctxt s0 k en ev hp q x args b ls rt y value a
Decl Map Root Fr Ev H Max Low Layout At Here Enter Ex).
Qed.
End QaxM.

Module QbkU.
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
Import QFM QaAN QaxM QcC QY QT Qahg QnR QZ Qaq QaK QQ Qt6 Qab QJ Qbh QN Qam Qar QG QaJ Qad Qxt Qd4 Qb2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition record_word {F}(s:state 64 F) tx msg (p:word 64):Prop:=
p=(msg+n2w 32)%w \/exists spec,call_mark spec /\
(p=(tx+n2w(record_offset spec))%w \/exists hp r base len,heap_ptr_at s hp /\
gas_cell s tx(record_offset spec)=Word(table_address r) /\truncate_row s hp r /\
instance_segments r base len /\contained_word base len p).

Lemma record_word_bound {F}(s:state 64 F) tx msg hp:
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
forall p,record_word s tx msg p ->w2n p+8<=w2n hp.
Proof.
intros Hp Msg Tx p [->|(spec & Kind & [->|(h & r & base & len & H & Slot & Tr & Seg & Cell)])].
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(heap_fold s hp h Hp H)as Eq;subst h.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str base len Seg)as(_ & _ & End).
unfold contained_word in Cell;lia.
Qed.

Lemma records_from_words {F}(s t:state 64 F)tx msg hp stop:
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->
call_records s t tx msg.
Proof.
intros Hp Stop Le Dom Byte Keep.
assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(h & r & H & Slot & Tr).
pose proof(heap_fold s hp h Hp H)as Eq;subst h.
exists stop,r;split;[exact Stop|split].
- unfold gas_cell;rewrite Keep;[exact Slot|right;exists spec;auto].
- apply(truncate_row_mono t hp stop r);[|exact Le].
apply(truncate_row_segments s t hp r Tr Dom Byte).
intros base len p Seg Cell;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,r,base,len;auto 6. }
split;[apply Keep;now left|intros(A & B);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) B))].
Qed.

Theorem emitter_records input ctxt s0 k en t ev tx msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log) en ->
frame_record ev ->active_child en ev ->heap_in_range en ->
(forall hp,heap_ptr_at en hp ->w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
owned_merge_log en ev (fun p=>record_word en tx msg p \/p=(ev+n2w 88)%w) ->
evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
heap_in_range t /\call_records en t tx msg.
Proof.
intros D start M Enter Fr Ev (hp & H & Lo & Max & Al) Fit Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(transfer_log_frontier en t _ hp ret (or_introl eq_refl) Me H Al Max Run)as(top & Stop & Align & Le & Limit).
split;[exists top;split;[exact Stop|split;[lia|auto]]|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(records_from_words en t tx msg hp top H Stop Le Dom Byte).
destruct(Fit hp H)as(Msg & Tx).
intros p Watch.
refine(emitter_older_word input ctxt s0 k en t ev hp ret p D M Enter Fr Ev H Max
(record_word_bound en tx msg hp H Msg Tx p Watch) _ Run).
destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a [->| ->];apply Clear;auto.
Qed.
End QbkU.

Module QcSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QFM QbkU QasU QbRj QY QT QU Qre QZ QoW QiL Qdh QQ Qac QbL Qia Qjm Qi4 QaH QN Qam QsM Qar Qke QaJ Qad Qbe QaS.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import SourceSemantics.
Local Opaque evaluate guest_table.

 
Lemma undo_record_word {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall p,record_word s tx msg p ->undo_read_cell s bs tx msg old fresh warm p.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
p [->|(spec & Kind & [->|(h & r & b & len & Ptr & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold contained_word;destruct Kind as[->| ->];cbn[record_offset];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q I))as Ready.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) Ready Same)as Id;subst q.
right;right;right;exists r,b,len;refine(conj I(conj _ (conj Seg Cell))).
right;right;exists(record_offset spec);split;[destruct Kind as[->| ->];cbn;tauto|exact Slot].
Qed.

Theorem beacon_replay_records {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/registered_storage_table prior tab) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
call_records w fin tx msg.
Proof.
intros(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame M Tr T K Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold gas_cell in Tr;rewrite Mem in Tr.
destruct(replay_target_separation w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r & Addr & Ready & Apart).
assert(Rs:reusable_instance_ready en hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w en hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T.
assert(Keep:forall a,undo_read_cell w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite <-Mem.
destruct(replay_region w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
destruct Run as[Del|(value & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Rs(proj1 M)T Del).
intros(c & k & Hit & Cont);pose proof(Apart b len c k R Hit);unfold segment_apart,contained_word in *;lia.
- apply(separated_row_set_word en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(apart_as_segments _ r)Apart b len R)C)))). }
assert(Words:forall a,record_word w tx msg a ->memory fin a=memory w a).
{ intros a A;exact(Keep a (undo_record_word w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a A)). }
destruct Run as[Del|(value & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
assert(P:heap_ptr_at fin hp)by(unfold heap_ptr_at;rewrite(Qi4.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(records_from_words w fin tx msg hp hp H P (N.le_refl _) (eq_trans D Dom)(eq_trans B Byt) Words).
- destruct(evaluate_invariants _ _ _ _ SetRun)as(D & _ & B & _).
destruct(setter_layout_globals en fin hp rv M Hen Al Lim SetRun)as(_ & top & P & _ & Span).
exact(records_from_words w fin tx msg hp top H P (proj1 Span) (eq_trans D Dom)(eq_trans B Byt) Words).
Qed.
End QcSE.

Module QbeW.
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
Import Qaw QFM QcQE QcQF QaeW QEf Qp5 QbDr QcSE Qc1 QmL QbWZ QcbC QaGY Qas QY QT QaW QU QaEj QaE QcM QoG QiL QQ Qac Qlp QCl Qia Quz Qhw QkA Qi4 QaQ QN Qam Qg4 QeH Qad.
Open Scope N_scope.
Local Opaque guest_table evaluate.


 
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem creation_replay(x ep e last:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame e=state_frame x ->witer journal_guard journal_body e last ->state_frame ep=state_frame last ->
(G ep /\preserves_reservations x ep bs tx msg fence first) /\epilogue_protected x ep /\replay_extension x ep bs tx msg /\call_records x ep tx msg /\group_pass x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Fe W Fl.
enough(End:(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\call_records x last tx msg /\group_pass x last log).
{ destruct End as((Gt & Pres) & Prot & R & Words & Pass).
exact(conj(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last ep Fl Gt)(preserve_reservations_trans x last ep bs tx msg fence first Pres(preserve_reservations_frame last ep bs tx msg fence first Fl)))(conj(epilogue_trans x last ep Prot(epilogue_frame last ep Fl))
(conj(replay_trans x last ep bs tx msg R(replay_frame last ep bs tx msg Fl))(conj(call_records_trans x last ep tx msg Words(call_records_frame last ep tx msg Fl))(pass_end x last ep log Fl Pass))))). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\call_records x last tx msg /\group_pass x last log)by exact(proj2 Post).
pose proof(epilogue_frame x e Fe)as Pe.
pose proof(replay_frame x e bs tx msg Fe)as Re.
pose proof(preserve_reservations_frame x e bs tx msg fence first Fe)as PeR.
pose proof(call_records_frame x e tx msg Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw & (Gw & Pres) & Pw & Rw & KeepW & PassW).
pose proof(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia) Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply beacon_state_frame;[exact FrEn|].
eapply beacon_heap_transfer;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(selected_undo_target head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(pass_end x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW & Keep).
destruct Target as(h & rr & Hh & Addr & Row & Zone & _).
pose proof(proj1(proj1 Gx))as(h0 & os & fs & ws & P0 & _ & Lim0 & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw & Hw & Lhw & _).
assert(Hen:heap_ptr_at en hw).
{ unfold heap_ptr_at;rewrite(f_equal (@globals _ _) FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold heap_ptr_at in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1 & os1 & fs1 & ws1 & P1 & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(h1=h)by(unfold heap_ptr_at in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(journal_group_step w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia) Low ltac:(lia) Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right];
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]))
as(GrF & Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
refine(call_records_trans x w u tx msg KeepW _).
refine(call_records_trans w fin u tx msg _ (call_records_frame fin u tx msg FrU)).
refine(beacon_replay_records w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(replay_trans x fin u bs tx msg _ (replay_frame fin u bs tx msg FrU)).
apply(replay_trans x w fin bs tx msg Rw);intro R.
refine(beacon_replay_reads w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(epilogue_trans x fin u _ (epilogue_frame fin u FrU)).
apply(epilogue_trans x en fin).
- apply(epilogue_trans x w en Pw).
refine(epilogue_trans w (set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) en _ (epilogue_frame _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low (p & P & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h & rr & Hh & Addr & Row & _).
pose proof(proj1(proj1 Gen))as(h0 & os & fs & ws & P0 & _ & Lim & _).
assert(h=h0)by(unfold heap_ptr_at in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low (p & P & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;auto)(proj1 Men) Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(setter_keeps_frontier low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(runtime_delete_writes en fin rr h rv (proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(row_segments_below en h rr c len Row Seg);unfold contained_word in C;lia.
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
exact(reusable_set_high en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval). }
enough(End:G fin /\preserves_reservations en fin bs tx msg fence first).
{ split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u FrU(proj1 End))|].
apply(preserve_reservations_trans x w u bs tx msg fence first Pres).
apply(preserve_reservations_trans w en u bs tx msg fence first(preserve_reservations_count w en bs tx msg fence first count FrEn)).
exact(preserve_reservations_trans en fin u bs tx msg fence first(proj2 End)(preserve_reservations_frame fin u bs tx msg fence first FrU)). }
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ destruct Target as(h & r0 & Hp & Addr & Row & _ & [(off & Ioff & Slot)|(Reg & Width & High)]).
* destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_delete head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
exact(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
* exact(beacon_inner_delete head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia) T Eval).
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
pose proof Target as(h & r0 & Hp & Addr & Row & Zone & [TxSlot|(Reg & Width & High)]).
* destruct TxSlot as(off & Ioff & Slot).
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
exact(set_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
* exact(beacon_inner_set head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia) T K V Eval).
Qed.
End Restore.
End QbeW.

Module QaDT.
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
Import QFM QbeW QaeW QEf Qp5 Qc1 QmL Qas QY QmE QT QU QNj QxC QjD QKR QaE QiL QQ QaB QJ Qac QkA QN Qux Qao Qau.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Theorem failed_creation_frames {F} root(start s t:state 64 F) child:
reached root start creation_finish_prefix s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
gas_cell s child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,s)=(None,t) ->
exists (x u:state 64 F),reached root start failed_create_restore x /\state_frame x=state_frame s /\
evaluate(failed_create_restore,x)=(None,u) /\state_frame t=state_frame u.
Proof.
intros Site Kind Kid Flag Run;destruct failed_prefix_shape as(Sel & Snap & Err).
rewrite Sel in Run,Site.
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Site (branch_run _ _ _ s _ G)) as At.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;change(evaluate(creation_select_snapshot,s)=(None,t)) in Run.
rewrite Snap in Run,At;destruct(normal_decl _ _ _ _ _ _ Run) as(snap & u & Read & B & ->).
set(x:=set_var(strlit "csnap")snap s) in *.
assert(Sh:One=shape_of snap).
{ rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite Read in Run;destruct(bool_decide _) eqn:SH;[exact(proj1(bool_decide_spec _) SH)|discriminate Run]. }
pose proof(reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ s snap Read Sh)) as Choice.
fold x in Choice;rewrite Err in B,Choice.
set(g:=Cmp Equal(child_gas_load 160)(panLang.Const(n2w 0)):exp 64) in *.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
assert(R:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold g in B;cbn [eval] in B;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|];try discriminate B;eexists;reflexivity. }
destruct R as(err & R).
assert(Kx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid).
pose proof(read_cell_word _ _ _ _ (QU.increment_eval x _ _ (n2w 160) Kx) R) as V.
assert(NZ:err<>n2w 0) by(intro Z;subst;exact(Flag V)).
assert(Test:eval x g=Some(ValWord(n2w 0))) by(unfold g;cbn [eval];rewrite R;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity).
rewrite Test in B;exists x,u;split;[exact(false_branch_reached _ _ _ _ _ _ Choice Test)|repeat split;try exact B].
Qed.

Lemma failed_replay_path {F} (s t:state 64 F) child:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
gas_cell s child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,s)=(None,t) ->
exists e w,state_frame e=state_frame s /\witer journal_guard journal_body e w /\state_frame t=state_frame w.
Proof.
intros M Kind Ch Fail Run.
destruct(failed_creation_frames _ s s t child (reached_root _ _)Kind Ch Fail Run)as(x & u & At & Fe & Body & End).
destruct(ordinary_call_exit _ _ _ _ _ Body Logic.I)as(vs & b & ls & rt & rv & z & _ & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (eq_trans (f_equal (@code _ _) Fe) (proj1 M)) Fn L)as ->.
destruct(restore_exit _ _ _ B)as(w & W & _ & ->).
exists(set_locals ls(dec_clock x)),w;split;[|split;[exact W|]].
- exact Fe.
- exact End.
Qed.

Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem creation_failed_step(x ep:state 64 F)child:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
has_word x(strlit "kind")(n2w 2) ->has_word x(strlit "child")child ->
gas_cell x child 160<>panSem.Word(n2w 0) ->evaluate(creation_finish_prefix,x)=(None,ep) ->
(G ep /\preserves_reservations x ep bs tx msg fence first) /\epilogue_protected x ep /\replay_extension x ep bs tx msg /\call_records x ep tx msg /\group_pass x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord K Ch Fail Run.
destruct(failed_replay_path x ep child M K Ch Fail Run)as(e & w & E & W & T).
exact(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep e w M Gx Lx Fit Before After Low Ord E W T).
Qed.
End Restore.
End QaDT.

Module QWe.
Import Lia.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.


Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QXd QxG Qqb QcX QgU Qtc QG Qa0 QJ Qaf Qab QQ QN QT Qbf QcY QU QY Qae Qac QeN QaT QZ QcZ QbH Qb1 QdF QbA QbF QbS Qak QbM QGb QG6 Qah Qcm QqB Qaa QaR.
Import QcQ Qdl QLf QxL QbD Q67 QjJ Qaq QaK Qbz.
Import Qai.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QzQ QqB QZ Qac QQ QY Qak QT QN QJ Qab Qaa Qaf QaIK Qae QgU Qao QdM.

Import Qdg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QNJ QxL QoS QHe QeP QJ Qaf Qaa Qay Qak Qav QbF Qbf QdF Qb1 Qi2 Qqb QcX QxG QrR QgU Qtc QrH Qmz QcZ QbH QbJ QjM Qkd QmZ Qac QQ Qab QN QT Qa0 Qcm QiO QaR QaO QxJ QY QU Qaj QaK QbA Qag Qah QzA.
Import alignment.
Import QabZ Qio Qaq QbE QZ QbM Qae QSm QTq QfH QbS QwM Qmn Qvu Qcn QiO QHe Qos Qlt.
Import QnS.

Import QeP Qai Qdg.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ QoG Quy QanA QoW Qar.
Import alignment.
Import QQ QakU QRF Qb2 Qj4 QkQ Qjz Qcg Qae QZ QaG Qac8 Qab QaX Qad Qhw Qac QlT Qbj Qa2.
Import Qbh QaBt QAZ QtD Qah Qrt QaD Qjm Qke QPj Qi4 QfE Qbb QAU Qd4.
Import QaIG QAt Qy5 QaE QiL QaFs.
Import QCt QaMy QatP QBx QaZ ProtectedGlobal Qhl.
Import QCA QcM Qaf QaA.
Import QCl QBg QawW Qam.

Import QAw QaTG.
Import Qb3b.
Import QaRy QazW.
Import QaUE.
Import QaWo QCQ.
Import QAj Qwe.
Import Qaa Qxp QbE Qaq QwI Qgh QAs QaQ Qbs Qazx QaIH.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import QbT QlM QeJ QdG Qap.
Import QnR QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 QbE Qaq Qjq Qax Qbi QB2 QN Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QcM QCA QCt QCQ Qhw Qab QBg Qrt.
Import QxU Qac.
Import Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo Qy5.
Import QGX.
Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QAt QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QAZ QtD QAw.
Import QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHB.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QI6 QkA QuM QGc QiL.
Import QHZ QGv QHF QIZ Qr7 QKR QbsE QAj Qxp QwI Qwe QoW Qam QoG QZ QgU.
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
Import Qaw Qit Qas QT Qd5 QKR Qr7 QaEj QaE QcM QiL QQ QbHJ QN QaJ Qdp.
Import QmL Qc1 QaeW Qac Qad QkA.
Import QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import Qaw QaeW Qamg QmL Qc5 Qr7 Qre QZ Qaq QbL QbE Qam Qad Qae.
Import alignment.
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
Import Qaw Qv6 QEM Qn4 QDu QnR Qbh QaH QaQ QN Qam Qar Qad.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qrj.
Import Qaw Qbn.
Import Qco.
Import QkN Qjm QuG Qia QaH Qbh Qeh Qb5 Qg0 Qn8 ProtectedGlobal Qah.
Import QL5 QwG QJc Qcg Qlz Qb2.
Import Qaq QbL Qgh QaAc QbE.
Import QaIH QaQ Qrt QwI QoW Q5y QaJ.
Import Qxp Qwe QAj QatP.
Import QAw QaBX QiL QaE Qazx QawW QtD.
Import QZY Q5B Qa2Y Qa0n QzQ Qdh Qit Qc5 QqB.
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
Import QFM QbeW QaeW QEf Qp5 Qc1 QmL Qas QY QmE QT QU QNj QxC QjD QKR QaE QiL QQ QaB QJ Qac QkA QN Qux Qao Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc Qoh Qak Qav.

Import QKR QaDT QeP Qai Qdg Qabc.
Import QhV QY.

Import QAH.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma live_epilogue {F}(mid ep:state 64 F)child:
mapped mid ->nested_child_rows mid child ->live_replay_data mid child ->evaluate(epilogue_call,mid)=(None,ep) ->
nested_child_rows ep child /\(forall a,w2n heap_limit<=w2n a ->memory ep a=memory mid a) /\live_replay_data ep child.
Proof.
intros M Seed Data Run;destruct(epilogue_exit mid ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- split;[exact(nested_rows_same_heap mid ep child(f_equal(@memory _ _)Fr)(f_equal(@memaddrs _ _)Fr)(f_equal(@be _ _)Fr)Seed)|].
split;[intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fr)|exact(live_replay_data_frame mid ep child Fr Data)].
- assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(live_replay_keeps e w child Me(live_replay_data_frame mid e child Fe Data)
(nested_rows_same_heap mid e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R & High & Dw).
split;[exact(nested_rows_same_heap w ep child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
split;[|exact(live_replay_data_frame w ep child Fw Dw)].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.

 
Theorem finish_entry_from_head input ctxt s0 k cut fin child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start cut ->reached QG.entry_call start QcX.finish_body fin ->cut<=clock fin ->active_child fin child ->
nested_child_rows fin child /\(gas_cell fin child 160<>panSem.Word(n2w 0) ->live_replay_data fin child).
Proof.
intros D start (Live & Data & _) Fin Cut Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(proj1 M)as C.
destruct(finish_iteration_origin start fin C Fin)as(head & pre & site & Head & Prefix & On & Route & Edge & Fs).
assert(Loop:reached driver head frame_loop pre).
{ clear - Prefix;induction Prefix as[|x y P' IH Enter I];[apply reaches_frame_loop|].
destruct(frame_loop_enter x Enter)as(w & G & Nz & Cl);eapply reached_child;[exact IH|apply(while_next_run _ _ _ w None y G Nz Cl I (or_introl eq_refl))]. }
assert(Late:cut+1<=clock pre).
{ destruct(frame_loop_enter pre On)as(w & G & Nz & Tick).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (route_reaches _ _ _ _ _ Route) Edge))as T;change(clock fin<=clock pre-1)in T;lia. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Head Loop))as Mp.
assert(Mi:mapped(dec_clock pre))by exact Mp.
destruct(finish_route_epilogue _ site (proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Mid;exact Mi).
assert(Ev:active_child(dec_clock pre)child).
{ unfold active_child in *;change(FLOOKUP(globals(state_frame fin))(strlit "ev")=Some(ValWord child))in Active.
rewrite Fs,End in Active;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Active.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm) eq_refl _ _ Run)in Active.
change(FLOOKUP(globals(state_frame mid))(strlit "ev")=Some(ValWord child))in Active;rewrite Mid in Active;exact Active. }
pose proof(Live head pre child Head Prefix On Late Ev)as Seed.
assert(Move:live_replay_data(dec_clock pre)child ->nested_child_rows fin child /\live_replay_data fin child).
{ intros L.
assert(S:nested_child_rows mid child)by exact(nested_rows_same_heap (dec_clock pre) mid child
(f_equal (@memory _ _)Mid)(f_equal (@memaddrs _ _)Mid)(f_equal (@be _ _)Mid)Seed).
destruct(live_epilogue mid ep child Mm S(live_replay_data_frame _ _ child Mid L)Run)as(R & _ & Le).
pose proof(eq_trans Fs End)as E.
exact(conj(nested_rows_same_heap ep fin child(f_equal (@memory _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)R)(live_replay_data_frame ep fin child E Le)). }
pose proof(Data head pre site fin child Head Prefix On Late Route Fs Fin Ev)as Give.
destruct(classic(unchanged_epilogue_entry(dec_clock pre)))as[Clean|Dirty].
- pose proof(clean_nested_finish_frame _ _ _ (proj1 Mi) Route Fs Clean)as E.
split;[exact(nested_rows_same_heap (dec_clock pre) fin child(f_equal (@memory _ _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)Seed)|].
intros Fail;change(gas_cell(state_frame fin)child 160<>panSem.Word(n2w 0))in Fail;rewrite E in Fail.
exact(proj2(Move(Give(or_intror Fail)))).
- destruct(Move(Give(or_introl Dirty)))as(R & L);exact(conj R(fun _=>L)).
Qed.

 
Theorem failed_creation_from_head {F}(fin ready mid:state 64 F)child:
mapped ready ->state_frame ready=state_frame fin ->has_word ready(strlit "kind")(n2w 2) ->has_word ready(strlit "child")child ->
gas_cell ready child 160<>panSem.Word(n2w 0) ->nested_child_rows ready child ->
(gas_cell fin child 160<>panSem.Word(n2w 0) ->live_replay_data fin child) ->
evaluate(creation_finish_prefix,ready)=(None,mid) ->
nested_child_rows mid child /\forall a,w2n heap_limit<=w2n a ->memory mid a=memory ready a.
Proof.
intros M Frame Kind Ch Fail Seed Data Run.
assert(L:live_replay_data ready child).
{ apply(live_replay_data_frame fin ready child Frame);apply Data.
change(gas_cell(state_frame fin)child 160<>panSem.Word(n2w 0));rewrite <-Frame;exact Fail. }
destruct(failed_replay_path ready mid child M Kind Ch Fail Run)as(e & w & Fe & W & Fw).
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(live_replay_keeps e w child Me(live_replay_data_frame ready e child Fe L)
(nested_rows_same_heap ready e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R & High & _).
split;[exact(nested_rows_same_heap w mid child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.

Lemma head_cell_at_prefix input ctxt s0 k cut head pre site fin rec off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start cut ->
reached QG.entry_call start driver head ->Qb1.driver_prefix head pre ->enters_loop frame_guard pre=true ->cut+1<=clock pre ->
reached QG.entry_call start frame_iteration(dec_clock pre) ->
follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site ->
child_run finish_invocation site QcX.finish_body fin ->
FLOOKUP(globals pre)(strlit "cur_cont")=Some(ValWord rec) ->~unchanged_epilogue_entry(dec_clock pre) ->
(FLOOKUP(globals pre)(strlit "journal_n")<>Some(ValWord(n2w 0)) ->
w2n heap_limit<=w2n(rec+n2w off)%w) ->
gas_cell fin rec off=gas_cell(dec_clock pre)rec off.
Proof.
intros D start (Live & Restore & _) H P On Late At Route Edge Cur Dirty High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(finish_route_epilogue _ site (proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Mid;exact Mi).
assert(Fin:state_frame fin=state_frame site)by(inversion Edge;reflexivity).
change(gas_cell(state_frame fin)rec off=gas_cell(state_frame(dec_clock pre))rec off);rewrite Fin,End,<-Mid.
change(memory ep(rec+n2w off)%w=memory mid(rec+n2w off)%w).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
- pose proof(empty_epilogue_state mid ep (proj1 Mm) Zero Run)as Eq.
change(gas_cell(state_frame ep)rec off=gas_cell(state_frame mid)rec off);now rewrite Eq.
- destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_iteration (dec_clock pre)(strlit "ev") D At ltac:(cbn;auto))as(child & Ev).
pose proof(finish_route_reaches_epilogue _ _ _ Route Step)as AtMid.
assert(F:active_child fin child).
{ unfold active_child;change(FLOOKUP(globals(state_frame fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm) eq_refl _ _ Run).
change(FLOOKUP(globals(state_frame mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At (route_reaches _ _ _ _ _ Route)) Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:nested_child_rows mid child)by exact(nested_rows_same_heap (dec_clock pre) mid child
(f_equal (@memory _ _)Mid)(f_equal (@memaddrs _ _)Mid)(f_equal (@be _ _)Mid)Seed).
apply(proj1(proj2(live_epilogue mid ep child Mm S(live_replay_data_frame _ _ child Mid
(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))).
apply High.
intros J;apply Populated;change(FLOOKUP(globals(state_frame mid))(strlit "journal_n")=Some(ValWord(n2w 0)));now rewrite Mid.
Qed.

Theorem head_finish_record input ctxt s0 k lower fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->executing_frame_records start ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start QcX.finish_body fin ->lower<=clock fin ->
exists ev rec,active_child fin ev /\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\
saved_words_check(load_table(memory fin)rec 48)(load_table(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(finish_iteration_origin start fin C Site)as(head & pre & call & AtHead & Prefix & On & Route & Edge & Fin).
assert(Loop:reached driver head frame_loop pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply reaches_frame_loop|].
destruct(frame_loop_enter a E)as(w & G & Nz & Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S (or_introl eq_refl))]. }
destruct(frame_loop_enter pre On)as(w & G & Nz & Tick).
pose proof(reached_trans _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _ (route_reaches _ _ _ _ _ Route) Edge)as Inside.
pose proof(path_clock_bound _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev & rec & Ev & Cur & Fr & Lo & Gap & Valid).
pose proof(path_code _ _ C _ _ Iter)as Ci.
assert(EvFin:active_child fin ev)by exact(eq_trans(finish_entry_current_key _ _ _ (or_introl eq_refl) Ci Inside) Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(finish_entry_current_record _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->gas_cell fin rec off=gas_cell pre rec off).
{ intros off Small;destruct(classic(unchanged_epilogue_entry(dec_clock pre)))as[Clean|Dirty].
- pose proof(clean_nested_finish_frame (dec_clock pre)call fin Ci Route Fin Clean)as E.
change(gas_cell(state_frame fin)rec off=gas_cell(state_frame(dec_clock pre))rec off);now rewrite E.
- apply(head_cell_at_prefix input ctxt s0 k lower head pre call fin rec off D Layout AtHead Prefix On ltac:(lia) Iter Route Edge Cur Dirty).
intros _;change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(reached_finish_kind _ _ _ C Site CurFin)as(kind & Kind & NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold load_table in *;change(saved_words_check(theWord(gas_cell fin rec 48))(theWord(gas_cell fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.







 
Theorem creation_kept_from_heads input ctxt s0 k cut fin ready mid child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start cut ->reached QG.entry_call start QcX.finish_body fin ->active_child fin child ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->frame_record child ->
reached QcX.finish_body fin creation_finish_prefix ready ->state_frame ready=state_frame fin ->
has_word ready(strlit "child")child ->has_word ready(strlit "kind")(n2w 2) ->
evaluate(creation_finish_prefix,ready)=(None,mid) ->cut<=clock mid ->creation_kept ready mid rec child.
Proof.
intros D start Inputs Fin Active Cur LowRec Fc Stage Frame Ch Kind Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(path_clock_bound _ _ _ _ Stage)as T2.
destruct(finish_entry_from_head input ctxt s0 k cut fin child D Inputs Fin ltac:(lia)Active)as(R & Data).
pose proof(nested_rows_same_heap fin ready child(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)R)as Seed.
destruct(classic(gas_cell ready child 160=panSem.Word(n2w 0)))as[Clean|Failed].
- exact(proj2(proj2 Inputs)fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time).
- destruct(failed_creation_from_head fin ready mid child(path_mapped _ _ _ _ M Visit)Frame Kind Ch Failed Seed Data Run)as(Rm & High).
split;[exact Rm|split].
+ intros a Up _;apply High;change(w2n heap_limit)with scratchStart;lia.
+ assert(W:forall i,List.In i [64;192] ->memory mid(child+n2w i)%w=memory ready(child+n2w i)%w);
[|unfold spendable,cell_nat,gas_cell;rewrite !W by(cbn;tauto);lia].
intros i I;apply High;change(w2n heap_limit)with scratchStart;pose proof Fc as(L & Roof & _);change(w2n child+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.

Theorem heads_supply_rollback_rows input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->(forall fin child,reached QG.entry_call start QcX.finish_body fin ->active_child fin child ->frame_record child) ->
(forall fin,reached QG.entry_call start QcX.finish_body fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec) ->
rollback_heads_from start 0 ->separated_rollback_entry_rows start.
Proof.
intros D start Sites Records Cursors Inputs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(proj1 M)as C.
destruct(checked_pair_order start M (Qav.declaration_base _ _ _ D)(live_saved_pairs_sound _ C Sites))as(U & P).
apply(rollback_sites_supply_rows start C);intros s child At Ch.
destruct(reached_rollback_prefix_data start s child C At Ch)as(head & pre & site & fin & ready & mid & Head & Prefix & On & Route & Fs & Fin & Active & Stage & Frame & Child & Run & Mem & Dom & Byte).
destruct(finish_entry_from_head input ctxt s0 k 0 fin child D Inputs Fin(N.le_0_l _)Active)as(R & Data).
pose proof(nested_rows_same_heap fin ready child(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)R)as Seed.
apply(nested_rows_same_heap mid s child Mem Dom Byte).
destruct(classic(has_word ready(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(noncreation_finish_skip ready mid Other Run)].
pose proof(reached_trans _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(Records fin child Fin Active)as Fr.
destruct(Cursors fin Fin)as(rec & Cur & LowRec).
exact(proj1(creation_kept_from_heads input ctxt s0 k 0 fin ready mid child rec D Inputs Fin Active Cur LowRec Fr Stage Frame Child Kind Run(N.le_0_l _))).
Qed.
End QWe.

Module Q9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv QeP Qdg Qao Qkc.
Import Qad QkD Qb3 Qab Qws QaI QU Qaj QY Qcy.

Import Qa6Q Qamr QJC QgQ Qau Qbq QaW QaC Qa0 Qay QbG QE5.
Import alignment.

 
Theorem publication_older_word {F}(s pub:state 64 F) hp fp sp x:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
follows_route allocation_route output_init s receipt_alloc pub ->w2n x+8<=w2n hp ->
memory pub x=memory s x /\FLOOKUP(globals pub)(strlit "bo")=Some(ValWord hp) /\
exists top,heap_ptr_at pub top /\w2n hp+88<=w2n top<=w2n heap_limit.
Proof.
intros Ms P O Route Low.
destruct Route as(q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & q3 & c & [= <-] & Ec & q4 & d & [= <-] & Ed & _ & <-).
assert(Alloc:evaluate(allocate_output,s)=(None,a)) by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b)) by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a hp fp sp Ms P O Alloc) as(Bo & Pa & Oa & Gap).
assert(Ma:memory a=memory s).
{ clear Ea Eb Clear Bo Pa Oa Gap.
unfold allocate_output in Alloc;rewrite evaluate_eqn in Alloc;cbn [evaluate_body eval extra.OPT_MMAP] in Alloc.
rewrite (proj1 Ms) in Alloc;cbn [option.OPTION_BIND] in Alloc;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate Alloc|];rewrite fix_clock_evaluate in Alloc.
destruct(evaluate(pc,_)) as [[r|] z] eqn:Bd;[destruct r|];try discriminate Alloc.
destruct(negb _);[discriminate Alloc|];destruct(is_valid_value _ _ _ _);[injection Alloc as <-|discriminate Alloc].
destruct(alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 Ms) P O L Bd) as (_ & _ & _ & _ & Mem).
exact Mem. }
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma'.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
assert(Room:w2n hp+88<=dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 88)));lia).
assert(G:globals b=globals a) by(apply(clearing_block_globals a b hp (proj1 Ma') Bo);[exact Al|exact Room|exact Clear]).
assert(Mb':forall y,w2n y+8<=w2n hp ->memory b y=memory a y).
{ intros y Y;destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Bo in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp p ls sh ret ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma') Look Al Room Body) as (_ & Keep).
apply Keep;left;lia. }
set(array:=heap_next hp(n2w 88)) in *.
assert(Pb:arena_pointers b array fp sp) by(unfold arena_pointers;rewrite G;exact Pa).
assert(Mb:mapped b) by(exact(mapped_preserved _ _ _ _ Clear Ma')).
destruct(installed_binding_edge [seq_second] at_receipt_array _ _ _ _ _ receipt_alloc b c (proj2(proj2 block_array_path)) (proj1 Mb) Ec) as(pc & ls & rt & val & mid & (vs & Args & L & _) & Run & ->).
destruct(count_bytes_read b vs Args) as(n & Ntx & ->);set(top:=heap_next array(array_bytes n)).
rewrite(proj1 Mb) in L;destruct(alloc_array_call _ _ _ _ (dec_clock b) mid array fp sp val (proj1 Mb) Pb Oa L Run) as(-> & Space & Pm & Om & Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp)).
{ rewrite(QaW.preserves_key_sound (strlit "bo") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock b)) mid _ (proj1 Mb) Run);change(globals(set_locals ls(dec_clock b))) with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid)) in *.
assert(Wrote:evaluate(tx_store,bound)=(None,d)) by(inversion Ed;subst;assumption).
assert(V:has_word bound(strlit "txs")array) by(unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(stored_word bound d _ (loc "txs") _ array (gas_address_eval bound _ _ 24 Gb) V Wrote) as(D & Value & Keep).
destruct(store_keeps_bindings _ _ _ _ Wrote) as(Ld & Gd).
split;[|split;[rewrite Gd;exact Gb|exists top;split;[unfold heap_ptr_at;rewrite Gd;exact(proj1 Pm)|split;[unfold top;lia|exact(proj1(proj2 Om))]]]].
rewrite Keep;[|intro E;rewrite E in Low;rewrite frame_slot_offset in Low by(pose proof(w2n_lt array);lia);lia].
change(memory mid x=memory s x);rewrite Mem;change(memory b x=memory s x);rewrite Mb' by exact Low;rewrite Ma;reflexivity.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme ProtectedGlobal Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv QeP Qdg Qao Qkc.
Import Qad QbG QkD Qb3 Qamr Qab Qa0 Qbq Qws QaC QaI QU Qaj QaW QY Qcy QgQ.
Import QE5.
Import Qoo Qaqu QJE Qacf QaG QaP QcD QdC Qbu Qah QfZ Qba QaZ QZ QcI.
Import Qa6Q QbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Import extra.
Import Qan QbY Qax Qb3 Qbsl Qcl Qcy.
Import QaA QE5 Qa0 QkD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qbm QdV QaO QbA Qws QdQ QkJ.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae Qa0.
Import QbG Qdb Qci.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qbb QbB QaV.
Import words.
Import Qch Qdz Qcd.
Import Qbi QbG Qbr QaV.
Import QfZ Qdv Qai QiO Qio Qamr Qay Qae QQ QcK Qck Qa5 Qax Qan QaY Qab Qbq QaO Qbc QiE QgY Qtf Qfq Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Import QLL QkD Qws Qcp QaC QY Qaj QaM Qah Qba.
Import QB9 Qacf QaP Qaa QaA QcD QZ QaI.
Import Qaqu QcZ Qag Qau QaB Qi9.
Import Qa0e QaHT QaAb QaG Qoo Qdv.
Local Opaque evaluate guest_table guestAst.

Lemma declaration_child_frame {F}(p q:prog 64)(s t:state 64 F):
descend declaration_tail p=Some q ->child_run p s q t ->memory t=memory s /\globals t=globals s.
Proof. intros Dq Run;destruct Run;cbn[descend]in Dq;try discriminate;split;reflexivity. Qed.

 
Theorem execute_caller_edge {F}(start en:state 64 F):mapped start ->
reached QG.entry_call start block_body en ->
exists u,reached QG.entry_call start exec_call u /\reached exec_call u block_body en /\
globals en=globals u /\memory en=memory u.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents QG.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & E)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls QG.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[eapply reached_child;[apply reached_root|exact Edge]|subst en;split;reflexivity]].
Qed.

Example block_environment_checked:
forallb(Qah.entry_ok(strlit "be")outside_block_callers)(functions guestAst)=true /\
keeps_key(strlit "be")outside_block_callers block_body=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem block_entry_word {F}(start b:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start first_system_site b ->lower<=clock b ->
exists before,reached QG.entry_call start exec_call before /\reached exec_call before first_system_site b /\
FLOOKUP(globals b)(strlit "be")=FLOOKUP(globals before)(strlit "be") /\
forall x hp,heap_ptr_at before hp ->w2n x+8<=w2n hp ->memory b x=memory before x /\FLOOKUP(globals b)(strlit "bo")=Some(ValWord hp).
Proof.
intros M B U P At Cut.
destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start b Route (proj1 M) At)as(pub & Pub & Path1).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(route_reaches _ _ _ _ _ Path1)as R1.
pose proof(path_clock_bound _ _ _ _ R1)as T1.
destruct(recover_route _ _ _ _ start pub block_array_path (proj1 M) Pub)as(s & Rs & Path2).
pose proof(route_reaches _ _ _ _ _ Path2)as R2;pose proof(path_clock_bound _ _ _ _ R2)as T2.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B U P eq_refl Rs _).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- lia. }
destruct Arenas as(hs & fs & ss & Ps & Os).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(recover_route _ _ _ _ start s (proj1 count_read_path) (proj1 M) Rs)as(e0 & Re & Path3).
pose proof(route_reaches _ _ _ _ _ Path3)as R3.
assert(Me:memory s=memory e0 /\globals s=globals e0).
{ destruct Path3 as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & -> & ->).
destruct(declaration_child_frame _ _ _ _ D1 E1)as(Ma & Ga);destruct(declaration_child_frame _ _ _ _ D2 E2)as(Mb & Gb).
split;congruence. }
destruct(execute_caller_edge start e0 M Re)as(before & Rb & Edge & Gb & Mb).
exists before;split;[exact Rb|split;[exact(reached_trans _ _ _ _ _ _ Edge(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2 R1)))|split]].
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_environment_checked) _ _ _ _ (proj1(path_mapped _ _ _ _ M Re)) (proj2 block_environment_checked)
(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2 R1)))),Gb;reflexivity. }
intros x hp Hp Low.
assert(Eh:hs=hp).
{ unfold heap_ptr_at in Hp;pose proof(proj1 Ps)as H;rewrite(proj2 Me),Gb,Hp in H;injection H as ->;reflexivity. }
subst hs.
destruct(publication_older_word s pub hp fs ss x Ms Ps Os Path2 Low)as(Kpub & Bo & top & Top & Fit).
set(fr:=word_points_to x(memory pub x)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n hp+32)by(intros a ->;lia).
assert(Ready:funded_block_frame pub hp(w2n hp+88)fr).
{ split;[exact Bo|split;[exists top;split;[exact Top|lia]|reflexivity]]. }
destruct(transaction_array_to_first _ pub b hp fr Mp Own Ready (lexical_prefix _ _ _ _ _ pub b Route Scan (proj1 Mp) Path1))as(Bb & _ & Cell).
split;[|exact Bb].
change(memory b x=memory pub x)in Cell;rewrite Cell,Kpub,(proj1 Me),Mb;reflexivity.
Qed.
End Q9a.

Module Qccf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Lemma raw_header_source {F}(start st:state 64 F):code start=guest_table ->reached QG.entry_call start header_address_site st ->
exists en si pl raw,reached QG.entry_call start payload_header_body en /\has_word en(strlit "si")si /\gas_cell en si 0=panSem.Word pl /\gas_cell en pl 0=panSem.Word raw /\has_word st(strlit "raw")raw.
Proof.
intros Code At;destruct raw_header_route as(U & Frame & U2 & F2).
destruct(recover_route _ _ _ _ _ _ U2 Code At) as(atbyte & Byte & q & after & [= <-] & Edge & Rem).
destruct(recover_route _ _ _ _ _ _ U Code Byte) as(en & Site & a1 & u & [= <-] & E1 & a2 & v & [= <-] & E2 & Tail).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(pl & ->);destruct(local_field_pointer en(strlit "si")0 pl V) as(si & Si & Object) end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V) as(raw & ->);destruct(local_field_pointer _ (strlit "pl")0 raw V) as(pl2 & Pl & Raw) end.
unfold has_word in Pl;cbn [locals set_var set_locals] in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as <-.
exists en,si,pl,raw;split;[exact Site|split;[exact Si|split;[exact Object|split;[exact Raw|]]]].
inversion Edge;subst;lazymatch goal with E:evaluate(byte_command,atbyte)=(None,?st2)|-_=>unfold has_word;rewrite(lexical_slot after_byte_steps beneficiary_header_mark byte_tail header_address_site (strlit "raw") st2 st (proj2 U2) F2 (eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ Code _ _ Byte)) Rem),(store_byte_locals _ _ _ _ E) end.
lazymatch type of Tail with follows_route _ _ ?bound _ _=>rewrite(lexical_slot before_byte_steps qualified_byte header_raw_tail (Seq byte_command byte_tail) (strlit "raw") bound atbyte (proj2(proj2 U)) Frame (path_code _ _ Code _ _ Site) Tail);apply bind_same end.
Qed.
End Qccf.

Module Qcm1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiE Qby7 Qdk Qdy Qju QT QU QbH QlB Qls Qax Qaax Q7T QZ QaI QaC Qbo Qcj Qfh Qcv Qck QbR QcK Qcd QaO QfW QdC Qa0 Qbq QaL QQ QalI QcI Qat Qf2 Qab Qai Qdv Q5Q Qccf Qdb QgY Qnl Qaf Qan QJ Qaa QN QcD Qa7 QG QH9 Qad Qcp Qao QNg Qau Qay Qae.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Definition hinv {F}(s:state 64 F)(hv:word 64)(V:word 64->word_lab 64):=
mapped s /\has_word s(strlit "h")hv /\
(exists hp,heap_ptr_at s hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit) /\
forall x,w2n hv+24<=w2n x ->w2n x+8<=w2n hv+40 ->memory s x=V x.

Lemma hinv_frame {F}(s t:state 64 F) hv V hp:hinv s hv V ->mapped t ->has_word t(strlit "h")hv ->
heap_ptr_at t hp ->w2n hv+40<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall x,w2n x+8<=w2n hv+40 ->memory t x=memory s x) ->hinv t hv V.
Proof.
intros(_ & _ & _ & W) Mt Ht P Lo Hi K;split;[exact Mt|split;[exact Ht|split;[exists hp;auto|]]].
intros x A B;rewrite K by lia;exact(W x A B).
Qed.

Definition hstore_ok(a:exp 64):=match fixed_offset(strlit "h")a with Some off=>(40<=?off)&&(off<=?4096)|None=>false end.
Lemma hdr_store_step {F} mk g(t s:state 64 F) a e q hv V:
mk(Seq(panLang.Store a e)q)=false ->caller_path mk g t(Seq(panLang.Store a e)q)s ->hinv s hv V ->
hstore_ok a=true ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I Ok;unfold hstore_ok in Ok;destruct(fixed_offset _ a)as[off|]eqn:Off;[|discriminate Ok].
apply andb_true_iff in Ok as(R1 & R2);apply N.leb_le in R1;apply N.leb_le in R2;assert(Rg:40<=off<=4096)by lia;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(s' & E & P').
destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
exists s';split;[exact P'|split;[|exact L]].
pose proof(fixed_address _ _ _ s hv Off H)as A.
assert(Ad:w2n(hv+n2w off)%w=w2n hv+off)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(hinv_frame s s' hv V hp I(mapped_preserved _ _ _ _ E M));
[unfold has_word;rewrite L;exact H|unfold heap_ptr_at;rewrite G;exact Hp|lia|lia|].
intros x X;exact(store_above s s' a e(hv+n2w off)%w(w2n hv+40)M A ltac:(lia)E x ltac:(lia)).
Qed.

Lemma hdr_dec_step {F} mk g(t s:state 64 F) k sh e q hv V:
mk(Dec k sh e q)=false ->caller_path mk g t(Dec k sh e q)s ->hinv s hv V ->k<>strlit "h" ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
assert(Step:exists v,caller_path mk g t q(set_var k v s))
by(inversion Path;subst;try congruence;eauto).
destruct Step as(v & P').
exists(set_var k v s);split;[exact P'|split;[|intros y Y;exact(set_var_key _ _ _ _(fun Q=>Y(eq_sym Q)))]].
apply(hinv_frame s(set_var k v s)hv V hp I M);[unfold has_word;rewrite set_var_key by exact Nk;exact H|exact Hp|lia|lia|intros;reflexivity].
Qed.

Lemma hdr_raise_step {F} mk g(t s:state 64 F) c eid ex q hv V:
mk(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)=false ->caller_path mk g t(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)s ->hinv s hv V ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I.
destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(s' & E & P').
exists s';split;[exact P'|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[vv|];[|discriminate E].
destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact(conj I eq_refl).
Qed.

Lemma hdr_bind_step {F} mk g(t s:state 64 F) k sh f args q hv V:
mk(DecCall k sh f args q)=false ->caller_path mk g t(DecCall k sh f args q)s ->hinv s hv V ->k<>strlit "h" ->
f=strlit "alloc" \/f=strlit "block_rlp_length" ->
exists s' hp,caller_path mk g t q s' /\hinv s' hv V /\(f=strlit "alloc" ->has_word s' k hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit) /\
forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk Ff;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ Nm Path)as(pc & ls & rt & val & z & Ent & Run & Edge & P').
eexists _,hp;split;[exact P'|cut(forall y,y<>k ->FLOOKUP(locals(set_var k val(set_locals(locals s)z)))y=FLOOKUP(locals s)y);
[intros Ly;cut(hinv(set_var k val(set_locals(locals s)z))hv V /\(f=strlit "alloc" ->has_word(set_var k val(set_locals(locals s)z))k hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit));
[intros(A1 & A2);exact(conj A1(conj A2 Ly))|]|intros y Y;rewrite set_var_key by(intro Q;apply Y;exact(eq_sym Q));reflexivity]].
pose proof Ent as(vs & Args & Look & Tick).
destruct Ff as[->| ->].
- destruct(allocator_effect s z(strlit "alloc")args pc ls rt val hp eq_refl M Ent Run Hp Hi)as((top & Top & Grow & Cap) & Keep & _).
pose proof(tracked_return s z(strlit "alloc")args pc ls rt val hp(proj1 M)eq_refl Ent Run Hp)as ->.
split;[|intros _;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|split;[exact Lo|exact Hi]]].
apply(hinv_frame s _ hv V top I);
[exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold has_word;rewrite set_var_key by exact Nk;exact H|exact Top|lia|exact Cap|intros x X;exact(Keep x ltac:(lia))].
- assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(block_rlp_length_frame(set_locals ls(dec_clock s))z hp val M Hp Hi Run)as(Hz & Keep).
split;[|intros Bad;discriminate Bad].
apply(hinv_frame s _ hv V hp I);
[exact(mapped_preserved _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold has_word;rewrite set_var_key by exact Nk;exact H|exact Hz|lia|exact Hi|intros x X;exact(Keep x ltac:(lia))].
Qed.

Lemma hdr_zero_step {F} mk g(t s:state 64 F) o k n q hv V z:
mk(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)=false ->
caller_path mk g t(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)s ->hinv s hv V ->
o=Some(None,None) ->has_word s k z ->w2n hv+40<=w2n z ->w2n z<=w2n heap_limit ->w2n n<=4096 ->
exists s',caller_path mk g t q s' /\hinv s' hv V /\locals s'=locals s.
Proof.
intros Nm Path I -> Kz Zlo Zhi Nb;pose proof I as(M & H & (hp & Hp & Lo & Hi) & W).
destruct(after_seq_path _ _ _ _ _ _ Nm Path)as(s' & E & P').
exists s';split;[exact P'|].
pose proof E as E';destruct(ordinary_call_exit _ _ _ _ _ E' Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
split;[|reflexivity].
cbn[extra.OPT_MMAP eval]in Args;rewrite Kz in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Gl:globals u=globals s)by exact(memzero_keeps_globals entry u _(proj1 M)Run).
apply(hinv_frame s _ hv V hp I);[exact(mapped_preserved _ _ _ _ Run(M:mapped entry))|exact H|unfold heap_ptr_at;cbn[globals set_locals];rewrite Gl;exact Hp|lia|lia|].
intros x X.
assert(N1:w2n n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(N2:w2n z+w2n n<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Zhi;lia).
assert(N3:w2n x+8<=w2n z \/w2n z+w2n n<=w2n x)by lia.
assert(Dz:has_word entry(strlit "dst")z)by reflexivity.
assert(Nz:has_word entry(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;reflexivity).
pose proof(memzero_separate_range entry z(w2n n)x Dz Nz N1 N2 N3)as Sep.
exact(run_memory_cell(function_body guestFn_memzero)entry x(proj1 M)Sep(_,entry)(reached_root _ _)eq_refl _ _ Run).
Qed.

Definition index_mark(p:prog 64):=match p with
|Seq(panLang.Call _ f(panLang.Load _(Op _[Var Local x;panLang.Const c])::_))_=>
bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(x=strlit "pl") &&(w2n c=?32)
|_=>false end.
Definition after_field_stores:=match header_address_site with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition field_stores_walk:=Eval vm_compute in after_field_stores.
Example field_stores_shape:after_field_stores=field_stores_walk.
Proof. vm_compute;reflexivity. Qed.

Lemma at_mark_state {F} mk g(t s:state 64 F) p:caller_path mk g t p s ->mk p=true ->t=s.
Proof. intros P M;inversion P;subst;congruence. Qed.

Definition kept {F}(s:state 64 F)(hv:word 64)(ks:list varname):=
List.Forall(fun k=>exists w,has_word s k w /\w2n hv+40<=w2n w /\w2n w<=w2n heap_limit)ks.
Lemma kept_same {F}(s s':state 64 F) hv ks:locals s'=locals s ->kept s hv ks ->kept s' hv ks.
Proof. intros L K;eapply List.Forall_impl;[|exact K];intros k(w & Hw & B);exists w;split;[unfold has_word;rewrite L;exact Hw|exact B]. Qed.
Lemma kept_other {F}(s s':state 64 F) hv ks k:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->
memb k ks=false ->kept s hv ks ->kept s' hv ks.
Proof.
intros L Nm K;apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(w & Hw & B).
exists w;split;[|exact B];unfold has_word;rewrite L;[exact Hw|].
intros ->;unfold memb in Nm;assert(T:existsb(fun x=>bool_decide(k=x))ks=true)by(apply existsb_exists;exists k;split;[exact Y|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
Lemma kept_add {F}(s s':state 64 F) hv ks k w:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->
has_word s' k w ->w2n hv+40<=w2n w ->w2n w<=w2n heap_limit ->kept s hv ks ->kept s' hv(k::ks).
Proof.
intros L Hw Lo Hi K;constructor;[exists w;auto|].
apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(v & Hv & B).
destruct(decide(y=k))as[->|Ne];[exists w;auto|exists v;split;[unfold has_word;rewrite L by exact Ne;exact Hv|exact B]].
Qed.

Ltac hdr_walk_step P I K :=
lazymatch type of P with caller_path ?mk ?g ?t ?p ?st=>lazymatch p with
|Seq(panLang.Store ?a ?e)?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_store_step mk g t st a e q _ _ eq_refl P I ltac:(vm_compute;reflexivity))as(s' & P' & I' & L');
pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|Dec ?k ?sh ?e ?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_dec_step mk g t st k sh e q _ _ eq_refl P I ltac:(discriminate))as(s' & P' & I' & L');
pose proof(fun Hm=>kept_other _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|Seq(If ?c(panLang.Raise ?eid ?ex)panLang.Skip)?q=>
let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_raise_step mk g t st c eid ex q _ _ eq_refl P I)as(s' & P' & I' & L');
pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args(Seq(panLang.Call ?o(strlit "memzero")[Var Local ?k2;panLang.Const ?n])?q)=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in
let s2:=fresh "s" in let P2:=fresh "P" in let I2:=fresh "I" in let L2:=fresh "L" in let K1:=fresh "K" in let K2:=fresh "K" in
destruct(hdr_bind_step mk g t st k sh f args _ _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' & z & P' & I' & A & L');
destruct(A eq_refl)as(Kz & Zlo & Zhi);
pose proof(kept_add _ _ _ _ k z L' Kz Zlo Zhi K)as K1;clear A P I K L';
destruct(hdr_zero_step mk g t s' o k2 n q _ _ z eq_refl P' I' eq_refl Kz Zlo Zhi ltac:(vm_compute;discriminate))as(s2 & P2 & I2 & L2);
pose proof(kept_same _ _ _ _ L2 K1)as K2;clear P' I' K1 L2 Kz Zlo Zhi;hdr_walk_step P2 I2 K2
|DecCall ?k ?sh(strlit "alloc")?args ?q=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_bind_step mk g t st k sh(strlit "alloc")args q _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' & z & P' & I' & A & L');
destruct(A eq_refl)as(Kz & Zlo & Zhi);
pose proof(kept_add _ _ _ _ k z L' Kz Zlo Zhi K)as K';clear A P I K L' Kz Zlo Zhi;hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args ?q=>
let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(hdr_bind_step mk g t st k sh f args q _ _ eq_refl P I ltac:(discriminate)(or_intror eq_refl))as(s' & z & P' & I' & _ & L');
pose proof(fun Hm=>kept_other _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|_=>rewrite(at_mark_state _ _ _ _ _ P ltac:(vm_compute;reflexivity));exact(conj I K)
end end.

Theorem field_stores_to_index {F}(t s:state 64 F) hv V:
caller_path index_mark indexed_transactions t after_field_stores s ->hinv s hv V ->
hinv t hv V /\kept t hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"].
Proof.
intros P I;rewrite field_stores_shape in P;unfold field_stores_walk in P.
assert(K:kept s hv [])by constructor.
hdr_walk_step P I K.
Qed.


Definition site_mark(p:prog 64):=match p with Seq(panLang.Store a v)_=>
match fixed_offset(strlit "h")a,fixed_offset(strlit "raw")v with Some 24,Some 32=>true|_,_=>false end|_=>false end.
Definition header_binding_h:=match find_binding(strlit "h")payload_header_body with Some b=>b|None=>panLang.Skip end.
Definition after_header_alloc:=match header_binding_h with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition site_route:=spine_route index_mark header_address_site.
Definition alloc_route:=spine_route byte_prefix header_binding_h.
Example header_routes:
unique_route site_route index_mark header_address_site indexed_transactions /\
spine_check site_route index_mark index_mark header_address_site=true /\
unique_route alloc_route qualified_byte header_binding_h(Seq byte_command byte_tail) /\
slot_route(strlit "h")(List.tl alloc_route)after_header_alloc=true /\
unique_route(List.tl alloc_route)qualified_byte after_header_alloc(Seq byte_command byte_tail) /\
slot_route(strlit "h")after_byte_steps byte_tail=true /\
header_binding_h=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]after_header_alloc /\
List.hd seq_first alloc_route=binding_tail /\
header_address_site=Seq(panLang.Store(increment(strlit "h")(n2w 24))(increment(strlit "raw")(n2w 32)))
(Seq(panLang.Store(increment(strlit "h")(n2w 32))(increment(strlit "raw")(n2w 52)))after_field_stores) /\
check_marks [] after_header_alloc=true /\writes_other_heap after_header_alloc=true /\
excludes_site mem_init_mark after_fork_routine after_header_alloc=true /\
forallb(excluded_entry site_mark Qcd.writer_family)(functions guestAst)=true /\
site_mark header_address_site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition header_alloc_mark(p:prog 64):=match p with
|DecCall k One f[panLang.Const w]_=>bool_decide(k=strlit "h") &&bool_decide(f=strlit "alloc") &&(w2n w=?248)
|_=>false end.
Example header_alloc_closed:
forallb(excluded_entry header_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry header_alloc_mark init_only)(functions guestAst)=true /\header_alloc_mark header_binding_h=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_allocation_heap {F}(start a0:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start header_binding_h a0 ->
lower<=clock a0 ->heap_ptr_at a0 hp ->w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct header_alloc_closed as(C & I & Mk).
assert(A:guest_arenas a0).
{ refine(paired_source_arena header_alloc_mark start a0 header_binding_h lower C I eq_refl eq_refl _ _ _ M B U P Mk At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact Lim.
Qed.

 
Theorem header_fields_at_index {F}(start pre:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock pre ->
reached QG.entry_call start indexed_transactions pre ->
exists st hv raw,reached QG.entry_call start header_address_site st /\has_word st(strlit "raw")raw /\
has_word st(strlit "h")hv /\has_word pre(strlit "h")hv /\
memory pre(hv+n2w 24)%w=panSem.Word(raw+n2w 32)%w /\memory pre(hv+n2w 32)%w=panSem.Word(raw+n2w 52)%w /\
kept pre hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"] /\
exists hp,heap_ptr_at pre hp /\w2n hv+40<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U Sv Tpre Rpre.
destruct header_routes as(U1 & S1 & U2 & Sl2 & U2r & Sl3 & Hb & Hd & Hs & Marks & Pure & NoMem & Excl & Obs).
destruct raw_header_route as(_ & _ & Ub & _).
destruct output_floor_checks as(_ & Closed & _).
destruct(recover_route _ _ _ _ start pre U1(proj1 M)Rpre)as(st & Rst & Route).
pose proof(path_mapped _ _ _ _ M Rst)as Mst.
pose proof(lexical_prefix _ _ _ _ _ st pre U1 S1(proj1 Mst)Route)as Lp.
 
destruct(recover_route _ _ _ _ start st Ub(proj1 M)Rst)as(atb & Rb & Route2).
pose proof(route_reaches _ _ _ _ _ Route2)as R2.
destruct Route2 as(q1 & aft & [= <-] & Eb & Rest2).
destruct(recover_route _ _ _ _ start atb U2(proj1 M)Rb)as(a0 & Ra0 & Route3).
pose proof(route_reaches _ _ _ _ _ Route3)as R3.
assert(Ta0:lower<=clock a0)by(pose proof(path_clock_bound _ _ _ _(reached_trans _ _ _ _ _ _ R3(reached_trans _ _ _ _ _ _ R2(cut_path_reaches _ _ _ _ _ Lp))));lia).
assert(Ar:alloc_route=binding_tail::List.tl alloc_route)by(vm_compute;reflexivity).
rewrite Ar in Route3,U2;destruct Route3 as(q0 & b0 & D0 & Edge0 & Rest3).
rewrite Hb in D0,Edge0,U2;cbn[descend]in D0;injection D0 as <-.
pose proof(path_code _ _(proj1 M)_ _ Ra0)as C0.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ a0 b0 U2 C0 Edge0)as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite C0,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st0)=_=>destruct(heap_alloc_return st0 z _ ret C0 eq_refl Call)as(p & Ptr & Space & Lim & -> & Mem & G) end.
change(heap_ptr_at a0 p)in Ptr.
assert(Ma0:mapped a0)by exact(path_mapped _ _ _ _ M Ra0).
pose proof(header_allocation_heap start a0 lower p M B U Sv Ra0 ltac:(lia) Ptr)as Pl.
specialize(Space Pl).
set(b0:=set_var(strlit "h")(ValWord p)(set_locals(locals a0)z))in *.
 
assert(Hb0:has_word b0(strlit "h")p)by(unfold b0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]).
pose proof(lexical_slot _ _ _ _(strlit "h")b0 atb U2r Sl2(path_code _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ Ra0 Edge0))Rest3)as K1.
inversion Eb;subst;match goal with E:evaluate(byte_command,atb)=(None,?a2)|- _=>
pose proof(store_byte_locals _ _ _ _ E)as K2;
pose proof(lexical_slot after_byte_steps beneficiary_header_mark byte_tail header_address_site(strlit "h")a2 st(proj2 Ub)Sl3
(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _(proj1 M)_ _ Rb))Rest2)as K3 end.
assert(Hst:has_word st(strlit "h")p)by(unfold has_word in *;rewrite K3,K2,K1;exact Hb0).
 
pose proof(reached_child _ _ _ _ _ _ Ra0 Edge0)as Rb0.
pose proof(path_code _ _(proj1 M)_ _ Rb0)as Cb0.
assert(NoInit:forall q st0 args,reached after_header_alloc b0 q st0 ->calls_here q(strlit "mem_init")args ->False).
{ intros q st0 args R Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cb0 NoMem R)as Absent.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
change(w2n(n2w 248:word 64))with 248 in Space.
assert(Fb:pointer_property(above_floor(w2n p+248))b0).
{ exists(heap_next p(n2w 248));split;[unfold b0;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|lia]. }
assert(Rs:reached after_header_alloc b0 header_address_site st).
{ exact(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Rest3)R2). }
destruct(runtime_heap_floor after_header_alloc b0(w2n p+248)Cb0 NoInit site_mark Excl Marks Pure Fb header_address_site st Rs Obs)
as(hs & Hs0 & Lhs & Uhs).
 
rewrite Hs in Lp.
pose proof(fun H=>after_seq_path _ _ _ _ _ _ H Lp)as X1;specialize(X1 eq_refl);destruct X1 as(st1 & E1 & Lp1).
pose proof(fun H=>after_seq_path _ _ _ _ _ _ H Lp1)as X2;specialize(X2 eq_refl);destruct X2 as(st2 & E2 & Lp2).
destruct(raw_header_source start st(proj1 M)Rst)as(en & si & pl & raw & _ & _ & _ & _ & Raw).
destruct(stored_word _ _ _ _ _ _(increment_eval _ _ _ _ Hst)(increment_eval _ _ _ _ Raw)E1)as(_ & W1 & K1').
destruct(store_keeps_bindings _ _ _ _ E1)as(L1 & G1).
assert(Hst1:has_word st1(strlit "h")p)by(unfold has_word;rewrite L1;exact Hst).
assert(Raw1:has_word st1(strlit "raw")raw)by(unfold has_word;rewrite L1;exact Raw).
destruct(stored_word _ _ _ _ _ _(increment_eval _ _ _ _ Hst1)(increment_eval _ _ _ _ Raw1)E2)as(_ & W2 & K2').
destruct(store_keeps_bindings _ _ _ _ E2)as(L2 & G2).
assert(Off24:w2n(p+n2w 24)%w=w2n p+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Off32:w2n(p+n2w 32)%w=w2n p+32)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:(p+n2w 24)%w<>(p+n2w 32)%w)by(intro Q;apply(f_equal(@w2n 64))in Q;lia).
assert(I2:hinv st2 p(memory st2)).
{ split;[exact(mapped_preserved _ _ _ _ E2(mapped_preserved _ _ _ _ E1 Mst))|split;[unfold has_word;rewrite L2;exact Hst1|split;[|intros;reflexivity]]].
exists hs;split;[unfold heap_ptr_at;rewrite G2,G1;exact Hs0|split;[lia|exact Uhs]]. }
pose proof(field_stores_to_index pre st2 p(memory st2)Lp2 I2)as((_ & Hpre & Floor & Words) & Kp).
exists st,p,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hpre|split;[|split;[|split;[exact Kp|exact Floor]]]]]]].
- rewrite(Words(p+n2w 24)%w ltac:(lia) ltac:(lia)),K2' by exact Ne;exact W1.
- rewrite(Words(p+n2w 32)%w ltac:(lia) ltac:(lia));exact W2.
Qed.



 
Fixpoint has_index_site(p:prog 64):bool:=index_mark p || match p with
|Seq a b|If _ a b=>has_index_site a || has_index_site b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_index_site b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_index_site b |_=>false end.
Definition index_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_index_site(fst(snd(snd d))))(functions guestAst))).
Definition index_free f:=negb(memb f index_callers).
Example index_free_checks:
forallb(excluded_entry index_mark index_free)(functions guestAst)=true /\
forallb(excluded_entry no_mark index_free)(functions guestAst)=true /\
excludes_site no_mark index_free limit_store_tail=true /\
keeps_local(strlit "h")limit_store_tail && nobind(strlit "h")limit_store_tail=true /\
index_mark indexed_transactions=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma h_kept_to_index {F}(p pre:state 64 F):code p=guest_table ->
reached limit_store_tail p indexed_transactions pre ->FLOOKUP(locals pre)(strlit "h")=FLOOKUP(locals p)(strlit "h").
Proof.
destruct index_free_checks as(Ex & Calls & Root & Keep & Mk).
intros C R;destruct(activation_split _ _ _ _ R)as[Lr|(q & s & f & args & b & ls & rt & Rq & Here & Enter & Lb)].
- exact(lreach_lkeep _ _ _ _ _ Keep Lr).
- exfalso.
assert(Cq:excludes_site no_mark index_free q=true).
{ clear -Rq C Root Calls;induction Rq;[exact Root|].
exact(exclusion_step no_mark index_free Calls _ _ _ _(path_code _ _ C _ _ Rq)H IHRq). }
assert(Fr:index_free f=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cq;
try(apply andb_true_iff in Cq;tauto).
destruct o as[[dst [[tag [k hh]]|]]|];try exact Cq;apply andb_true_iff in Cq;tauto. }
pose proof(path_code _ _ C _ _ Rq)as Cs.
pose proof(excluded_body index_mark index_free Ex s f args b ls rt Cs Enter Fr)as Eb.
pose proof(excluded_reach index_mark index_free Ex b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as No.
congruence.
Qed.
End Qcm1.

Module QczR.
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
Import extra.
Import QU Qav Qcm1 Qap QZ Qak Qfp QbQs Qb2r QbQm QfN Qf4 Qa31 QfC Qfu QfW QfJ QcJ QQ Qab Qai Q5Q Qf5 Qdb QfQ Qe0 Qeo Qaf QJ QaY Qag QaP Qcad QbV7 QbQl QckC Qf6 QcN2 Qaa QN QG Qd6 QcL Qad Qcwk QeZ Qau Qae.
Import Qcf Qf2 QbR Qcv QgR Qax.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma kept_word {F}(s:state 64 F) hv ks k:kept s hv ks ->List.In k ks ->exists w,has_word s k w /\w2n hv+40<=w2n w /\w2n w<=w2n heap_limit.
Proof. intros K I;exact(proj1(List.Forall_forall _ _)K k I). Qed.

Example request_tail_shape:after_request_encoding=
Seq(panLang.Call(Some(None,None))(strlit "compute_requests_hash")[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")])
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 64)]);panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 72)]);Var Local(strlit "bh")])
(panLang.Return(Var Local(strlit "h")))).
Proof. vm_compute;reflexivity. Qed.

Lemma call_keeps_locals {F} f args q(s t:state 64 F) r:
evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(r,t) ->normal_or_return r ->
exists u,locals u=locals s /\evaluate(q,u)=(r,t).
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[r1 u1]eqn:E1.
destruct r1 as[r1|].
- injection E as <- <-.
destruct(ordinary_call_exit _ _ _ _ _ E1 N)as(vs & p & ls & rt & v & u & _ & _ & _ & Bad & _);discriminate Bad.
- destruct(ordinary_call_exit _ _ _ _ _ E1 Logic.I)as(vs & p & ls & rt & v & u & _ & _ & _ & _ & ->).
exists(set_locals(locals s)u);split;[reflexivity|exact E].
Qed.

Lemma request_tail_returns_h {F}(u t:state 64 F) ret hv:has_word u(strlit "h")hv ->
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),t) ->ret=ValWord hv.
Proof.
intros H E;rewrite request_tail_shape in E.
destruct(call_keeps_locals _ _ _ _ _ _ E Logic.I)as(u1 & L1 & E1).
destruct(call_keeps_locals _ _ _ _ _ _ E1 Logic.I)as(u2 & L2 & E2).
rewrite evaluate_eqn in E2;cbn[evaluate_body eval]in E2.
assert(H2:FLOOKUP(locals u2)(strlit "h")=Some(ValWord hv))by(rewrite L2,L1;exact H).
rewrite H2 in E2;destruct(_ <=? _)%N in E2;[injection E2 as <- _;reflexivity|discriminate E2].
Qed.

Example request_tail_floor_checks:check_marks [] after_request_encoding=true /\writes_other_heap after_request_encoding=true /\
excludes_site mem_init_mark after_memory_init after_request_encoding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem header_beneficiary_return input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->
(forall x,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si) ->w2n si+96<=w2n pl ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
ret=ValWord hdr /\exists st raw,reached QG.entry_call start header_address_site st /\has_word st(strlit "raw")raw /\
has_word st(strlit "h")hdr /\memory fin(hdr+n2w 24)%w=Word(raw+n2w 32)%w /\allocated_through(w2n hdr+40)(globals fin).
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Keys Gap Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(payload_header_scratch_layout start en M B Site)as Layout.
destruct(payload_copy_older_words en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(header_copy_heap_floor en p (w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(older_words_at_indexed_transactions p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(reached_trans _ _ _ _ _ _ At Next)as To;pose proof(reached_trans _ _ _ _ _ _ Site To)as Here.
destruct(transaction_digest_at_reached_call en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(withdrawal_digest_at_reached_transaction_trie en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & Bw).
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(header_trie_payload_slot en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia|rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia]).
destruct(returning_trie_descriptor_loads pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:indexed_descriptor_values pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold tx_length_cell in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite frame_slot_offset;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(indexed_values_raise hdr mark ptr len ltac:(lia) Range)Nz))). }
pose proof(reached_return_time _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
 
destruct(header_fields_at_index start pre lower M B Prior Saved ltac:(pose proof(evaluate_clock _ _ _ _ End);lia) Here)
as(st & hv & raw & Rst & Raw & Hst & Hpre & W24 & W32 & Kp & hp & Hhp & HpLo & HpHi).
pose proof(h_kept_to_index p pre(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site At))Next)as Hk.
unfold has_word in Hpre,Key;rewrite Hk,Key in Hpre;injection Hpre as <-.
destruct(kept_word _ _ _(strlit "txr")Kp ltac:(cbn;tauto))as(txr & Ht & TxLo & _).
unfold has_word in Ht,Dest;rewrite Dest in Ht;injection Ht as <-.
destruct(kept_word _ _ _(strlit "wr")Kp ltac:(cbn;tauto))as(wr & Hw & WrLo & _).
unfold has_word in Hw,W;rewrite W in Hw;injection Hw as <-.
set(top:=(hdr+n2w 40)%w).
assert(Top:w2n top=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot8:(hdr+n2w 24+n2w 8)%w=(hdr+n2w 32)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Tp:sponge_block_table pre top).
{ exact(sponge_block_table_frame pre pre hdr top T ltac:(lia) eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(Ap:allocated_through(w2n top)(globals pre))by(exists hp;split;[exact Hhp|lia]).
assert(OrdA:0<n ->descriptor_order start top arr).
{ intros Pos;destruct(Ord Pos)as(_ & [Le|Kx]);[lia|right;exact Kx]. }
assert(OrdS:descriptor_order start top(hdr+n2w 24)%w).
{ right;intros x X;pose proof(Keys x X);lia. }
assert(Pair:remembered_pair pre(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w)by(split;[exact W24|rewrite Slot8;exact W32]).
destruct(transaction_trie_keeps_pair input ctxt s0 k pre last top dst wd arr n mark ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Here End Ap Tp Dest ltac:(lia) Fit W HpM ReadA ReadN OrdA Bound ltac:(lia) Vpre Prior Saved OrdS ltac:(lia) ltac:(lia) Pair ltac:(lia))
as(b & Path & Rest & Out & CreditB & Loc & Tab & PairB).
pose proof(reached_trans _ _ _ _ _ _ Here Path)as Hb.
destruct(returning_withdrawals_pair input ctxt s0 k b last top wd ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Hb CreditB Out ltac:(lia) ltac:(pose proof(w2n_lt heap_limit);lia) Tab Prior Saved OrdS ltac:(lia) ltac:(lia) PairB Rest ltac:(lia))
as(u & last' & More & Finish & Fl & Pu).
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Path More))as PB.
pose proof(reached_trans _ _ _ _ _ _ Site PB)as Bs.
destruct(request_encoding_prefix u last' top ret(path_mapped _ _ _ _ M Bs)Fl Finish)
as(base & hp2 & m & u2 & lastu & HitU & U & SmallN & Reqs & Hu & LowBase & Space & Prefix & Lk & Keep2).
pose proof(reached_trans _ _ _ _ _ _ Bs HitU)as Us.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Path More)HitU)as PU.
pose proof(header_hash_caller_slots pre u2(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(late_digest_at_transaction_trie true en fin pre hdr ret Me Hp Cap Run To)as(rh & R & RL & RF).
destruct(late_digest_at_transaction_trie false en fin pre hdr ret Me Hp Cap Run To)as(bh & BH & BL & BF).
destruct(kept_word _ _ _(strlit "rh")Kp ltac:(cbn;tauto))as(rh' & Hr' & RhLo & _).
unfold has_word in Hr',R;cbn[digest_key]in R;rewrite R in Hr';injection Hr' as <-.
destruct(kept_word _ _ _(strlit "bh")Kp ltac:(cbn;tauto))as(bh' & Hb' & BhLo & _).
unfold has_word in Hb',BH;cbn[digest_key]in BH;rewrite BH in Hb';injection Hb' as <-.
assert(Ru:has_word u2(strlit "rh")rh)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact R).
assert(Bu:has_word u2(strlit "bh")bh)by(unfold has_word;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact BH).
assert(Hu2:has_word u2(strlit "h")hdr)by(unfold has_word;rewrite(Slots _ (or_intror(or_intror(or_introl eq_refl))));rewrite Hk;exact Key).
pose proof(header_hash_suffix_prefix u2 lastu base hp2 m rh bh top ret(path_mapped _ _ _ _ M Us)
(request_hash_sha_globals start u2 M B Us)(request_hash_keccak_layout start u2 M B Us)
Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)ltac:(lia)ltac:(pose proof(w2n_lt heap_limit);lia)ltac:(lia)ltac:(pose proof(w2n_lt heap_limit);lia)Prefix ltac:(lia)U)as Out2.
destruct header_hash_spine as(Closed & Spine & _).
pose proof(spine_caller_path header_hash_marker header_trie_leaf Closed payload_header_body Spine en u2 after_request_encoding(proj1 Me)(reached_trans _ _ _ _ _ _ To PU)eq_refl)as Path0.
destruct(caller_path_exit_memory _ _ _ _ _ Path0 _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold memory_globals in Data;injection Data as Mem G.
split;[exact(request_tail_returns_h u2 lastu ret hdr Hu2 U)|].
exists st,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|]]].
destruct Pu as(P24 & _).
split;[rewrite Mem,Out2,Keep2;[exact P24|..];lia|].
destruct request_tail_floor_checks as(Mk1 & Pu1 & No1).
assert(Fu:allocated_through(w2n hdr+40)(globals u2))by(exists hp2;split;[exact Hu|destruct Space;lia]).
pose proof(returning_marked_heap_floor _ u2 lastu _ ret(path_code _ _(proj1 M)_ _ Us)Mk1 Pu1 No1 Fu U)as Fl2.
rewrite G;exact Fl2.
Qed.
End QczR.

Module QdlE.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QasP QAK QaDG Qara QaoW Qaug QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Import Qbge QhX Qah QaA.
Import Qbia Qa0b QaXp Qbib Qbr QcJ QaIu QbCT QbvJ QhR.
Import QbGQ.
Theorem setup_attempt_raw_payload input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,(exists raw,memory b pl=Word raw /\w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si) /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & RawC & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
fold si in RawC;fold pl in RawC.
assert(GapRaw:w2n((base+n2w 62)+n2w 32)%w+27<=w2n si)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;exact Gap).
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(RawFront:w2n sponge_frontier<=w2n((base+n2w 62)+n2w 32)%w).
{ rewrite <-WORD_ADD_ASSOC,word_add_n2w,frame_slot_offset by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia);lia. }
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exists(base+n2w 62)%w;split;[rewrite MemB,Saved by lia;exact RawC|exact(conj RawFront GapRaw)]|];split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold heap_ptr_at in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(installed_input_witness_rows input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold heap_ptr_at in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists (w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End QdlE.

Module QdlF.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Import QaBp Qagw Qafo Qafn QadT Qae5 Qk2 QkZ QmS Qnk.
Import Qa3Y QajD Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc Qaqr Qaq8 Qah QaW QaZ.
Import Qa5h Qa5i QasP QAK QaDG Qara QaoW Qaug QbW QaP.
Local Opaque guestAst evaluate_decls.
Import Qa6K Qaly QalG Qalc.
Import Qa6L QbT Qap Qay.
Import Qbge QhX Qah QaA.
Import Qbia Qa0b QaXp Qbib Qbr QcJ QaIu.
Import QbGQ QbpB Qbm8 Qbsj Qbic QbpC QeD Qbb QaWe QbCT Qb2q QaGn Qbie Qasr Qlx QawS Qanc.
Import QaVo QdlE.
Theorem attempt_raw_payload input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl raw,has_word u(strlit "si")si /\memory u si=Word pl /\memory u pl=Word raw /\w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si.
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
destruct(setup_attempt_raw_payload input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & (raw & RawB & GapR) & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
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
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_decodes_registered_witness db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,raw;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[rewrite Keep by lia;exact RawB|exact GapR].
Qed.
End QdlF.

Module QbXz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qej QaSt Qau3 Qf7 Qbr Qbb Qe7 Qaa QJ Qaf Qan QaM Qce Qag QT QN QU Qci Qbc Qmd QY Qcp Qdc.
Import Qax Qbm QFA QaV QG QF4 Qclm QeL QaVo QdlF QaWk QaPJ.
Import SourceSemantics Parameters.
Import Qa0 Qaa QbH Qao QQ Qav Qak QU.
Import lemmas.
Import Qap.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition payload_binding_mark(p:prog 64):=match p with
| DecCall _ _ f _ _=>bool_decide(f=strlit "payload_header") |_=>false end.
Example payload_binding_unique_check:
forallb(excluded_entry payload_binding_mark outside_execute)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated payload_binding_mark outside_execute p)) QG.entry_call=[] /\
payload_binding_mark header_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem unique_header_binding_state {F}(start s t:state 64 F):
code start=guest_table ->reached QG.entry_call start header_binding s ->
reached QG.entry_call start header_binding t ->s=t.
Proof.
intros C A B;destruct payload_binding_unique_check as(Closed & Static & Mark).
exact(unique_marked_state _ _ Closed QG.entry_call start header_binding s t C Static Mark A B).
Qed.

 
Theorem header_binding_raw input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->
forall si pl,has_word h(strlit "si")si ->memory h si=Word pl ->
exists raw,memory h pl=Word raw /\w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Root si pl Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si' & pl' & fin & key & Si' & Pl & Obj' & _ & _ & _ & _ & _ & Desc).
destruct Desc as(Size & arr & n & Pa & Nu & N & _).
destruct(header_binding_scan_data st h pl' arr n (path_code _ _ C _ _ Reach) Pl Pa Nu ltac:(lia) Route)
as(_ & Mem & _ & _ & _ & Loc).
destruct(attempt_raw_payload input ctxt s0 k st D Reach)as(si2 & pl2 & raw & S2 & O2 & R2 & G2).
unfold has_word in Si,S2;rewrite Loc,S2 in Si;injection Si as ->.
rewrite Mem,O2 in Obj;injection Obj as ->.
exists raw;rewrite Mem;exact(conj R2 G2).
Qed.
End QbXz.

Module QaFz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qag QbH Qcj Qax QdS QeP QcW QhR QjX.
Import QfK QfL Qgl Qbik Qb2I QbWf Qcan QbvQ Qb2K QbpH QaWk QbQF Qcm1 QczR QdX QbXz Qccf Qbc QeL QaM Qan Qfg Qaa Q5Q Qak Qav Qap Qb2J Qej.
Import Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy.
Import QU5 QGW QS6 Qb3 Qbs QkD Qbm QdV QaO QbA Qws QdQ QkJ.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae Qa0.
Import QbG Qdb Qci.
Import QaA Qamr QgQ QJC Qcu QcD Q59 Qb6 Qbu QdC QaI QaZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Local Definition hdr_to_execution(p:prog 64):=forall F(s caller:state 64 F),
code s=guest_table ->reached p s exec_call caller ->
FLOOKUP(locals caller)(strlit "hdr")=FLOOKUP(locals s)(strlit "hdr").
Local Lemma hdr_seq p q:excludes_site ProofBatch0060.Qbik.exec_marker outside_system p=true ->
keeps_local(strlit "hdr")p=true ->hdr_to_execution q ->hdr_to_execution(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(excluded_reach _ _ ProofBatch0060.Qbik.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);exact(keeps_local_sound _ (p,s) Frame _ _ W (or_introl eq_refl))end.
Qed.
Local Lemma hdr_binding key sh f args q:outside_system f=true ->key<>strlit "hdr" ->
hdr_to_execution q ->hdr_to_execution(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ ProofBatch0060.Qbik.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(excluded_reach _ _ ProofBatch0060.Qbik.outside_constructor _ _ _ _ (child_code _ _ _ _ C E) No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma hdr_decl key sh exp q:key<>strlit "hdr" ->hdr_to_execution q ->hdr_to_execution(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem execution_caller_header_slot:hdr_to_execution constructor_tail.
Proof.
assert(Stop:hdr_to_execution execute_suffix)by(intros F s caller C Path;rewrite(execute_suffix_caller s caller C Path);reflexivity).
repeat first[exact Stop|apply hdr_seq;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply hdr_binding;[vm_compute;reflexivity|discriminate|]|apply hdr_decl;[discriminate|]].
Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Local Example environment_header_slot:slot_route(strlit "hdr")after_alloc_to_execute setup_after_alloc=true.
Proof. vm_compute;reflexivity. Qed.

 
Local Definition heads:=match environment_prefix with Seq a (Seq b (Seq c (Seq d (Seq e _))))=>[a;b;c;d;e] |_=>[] end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0) end.
Local Example prefix_shape:environment_prefix=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq write_beneficiary beneficiary_prefix)))).
Proof. vm_compute. reflexivity. Qed.

Lemma environment_alloc_locals {F}(s t:state 64 F):mapped s ->evaluate(env_alloc,s)=(None,t) ->locals t=locals s.
Proof.
intros M E;unfold env_alloc in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
reflexivity.
Qed.

Lemma environment_store_step {F}(s t:state 64 F) off e q be:off<120 ->mapped s ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->
evaluate(Seq(panLang.Store(be_address off)e)q,s)=(None,t) ->
exists u,evaluate(q,u)=(None,t) /\mapped u /\locals u=locals s /\globals u=globals s /\
forall a,w2n a+8<=w2n be ->memory u a=memory s a.
Proof.
intros K M B Fit Run;destruct(seq_done _ _ _ _ Run)as(u & S & R).
destruct(environment_store_words off e K F s u be M B Fit S)as(G & W).
exists u;split;[exact R|split;[exact(mapped_preserved _ _ _ _ S M)|split;[exact(proj1(store_keeps_bindings _ _ _ _ S))|exact(conj G W)]]].
Qed.

Theorem environment_beneficiary_word {F}(s t:state 64 F) hp fp sp hdr key:mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hdr")hdr ->w2n hdr+32<=w2n hp ->memory s(hdr+n2w 24)%w=Word key ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\memory t(hp+n2w 32)%w=Word key.
Proof.
intros M P O H Low K Run.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b hp fp sp M P O Alloc) as(B & _ & _ & Fit & Mem).
pose proof(environment_alloc_locals s b M Alloc)as Lb.
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 120)));lia).
pose proof(mapped_preserved _ _ _ _ Clear Mb)as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(lia) Body) as(G & W).
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord hp));rewrite G;exact B).
assert(Kc:forall a,w2n a+8<=w2n hp ->memory(set_locals(locals b)mid)a=memory s a).
{ intros a L;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia]. }
rewrite prefix_shape in Writes.
destruct(environment_store_step _ _ 0 _ _ hp ltac:(lia) Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & K1).
destruct(environment_store_step _ _ 8 _ _ hp ltac:(lia) M1 ltac:(rewrite G1;exact Bc) Room W1)as(d2 & W2 & M2 & L2 & G2 & K2).
destruct(environment_store_step _ _ 16 _ _ hp ltac:(lia) M2 ltac:(rewrite G2,G1;exact Bc) Room W2)as(d3 & W3 & M3 & L3 & G3 & K3).
destruct(environment_store_step _ _ 24 _ _ hp ltac:(lia) M3 ltac:(rewrite G3,G2,G1;exact Bc) Room W3)as(d4 & W4 & M4 & L4 & G4 & K4).
assert(Slot:w2n(hdr+n2w 24)%w+8<=w2n hp)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
apply(beneficiary_at_block_setup d4 t hp hdr key M4);[rewrite G4,G3,G2,G1;exact Bc|unfold has_word;rewrite L4,L3,L2,L1;change(FLOOKUP(locals b)(strlit "hdr")=Some(ValWord hdr));rewrite Lb;exact H|exact Room| |exact W4].
rewrite K4,K3,K2,K1,Kc by exact Slot;exact K.
Qed.

Import Qai.
Theorem execute_block_beneficiary_range_cut input ctxt s0 k before lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start exec_call before ->
exists st raw be hdr,reached QG.entry_call start header_address_site st /\has_word st(strlit "raw")raw /\
has_word st(strlit "h")hdr /\has_word before(strlit "hdr")hdr /\
FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\memory before(be+n2w 32)%w=Word(raw+n2w 32)%w /\
w2n sponge_frontier<=w2n(raw+n2w 32)%w /\w2n(raw+n2w 32)%w+27<=w2n hdr /\allocated_through(w2n hdr+40)(globals before).
Proof.
intros D start Prior Saved Cut A.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(header_input_before_payload input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:has_word e(strlit "si")si) end.
{ unfold has_word;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(header_beneficiary_return input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(path_clock_bound _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(raw_header_source start st (proj1 M) Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 (proj1 M) En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 (proj1 M) To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:allocated_through(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(execution_constructor_to_validation_cut start resumed before (hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before (hdr+n2w 40)%w (w2n(hdr+n2w 24)%w) D Root Next Arenas Floor
(ex_intro _ ws (conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves_cut start env before (hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w (N.le_refl _) ltac:(lia) ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia) ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(environment_arenas start env lower M Base Prior Saved E ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before (proj1 Me) Rest)as(t & Path & Tail).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Me) _ _ At) Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Me) Path))as(last & Run & Mg).
assert(Hb:has_word before(strlit "hdr")hdr).
{ unfold has_word;rewrite(execution_caller_header_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(He:has_word env(strlit "hdr")hdr).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup env execute_suffix before) in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Steps).
assert(Sk':evaluate(panLang.Skip,env)=(None,i)) by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,env)=(None,j)) by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix) by(exact(proj2(proj2 U))).
pose proof(lexical_slot _ _ _ _ _ _ _ U' environment_header_slot (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Me)) Steps) as Slots.
unfold has_word in *;rewrite <-(global_call_locals _ _ _ _ _ Alloc),<-Slots;exact Hb. }
destruct(environment_beneficiary_word env last hp fp sp hdr _ Me P O He ltac:(lia) Kenv Run)as(Be & Cell).
exists st,raw,hp,hdr;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hb|]]]].
rewrite <-(f_equal fst Mg:memory last=memory before),<-(f_equal snd Mg:globals last=globals before).
refine(conj Be(conj Cell(conj FrontRaw(conj RawBound _))));rewrite(f_equal snd Mg:globals last=globals before);exact Ab.
Qed.
End QaFz.

Module Qbs3.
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
Import QJ QG QN QT Qaf Qbu QaB QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QH9 QaL.
Import QeX QqZ Qah QU Qaf.
Section Prefix.
Variables (mark:prog 64->bool) (allow:funname->bool).
Fixpoint normal_prefix_effects(p:prog 64):bool:=if mark p then true else match p with
|Seq a b=>effect_body loop_control(fun _ _=>false)allow a &&normal_prefix_effects b
|Dec _ _ _ b=>normal_prefix_effects b
|DecCall _ _ f _ b=>allow f &&normal_prefix_effects b
|_=>false end.
Theorem normal_prefix_word {F} root(start:state 64 F) addr target u p s:
code start=guest_table ->returning_cell_calls root start addr allow ->caller_path mark target u p s ->
reached root start p s ->normal_prefix_effects p=true ->memory u addr=memory s addr.
Proof.
intros C Calls Path;induction Path;intros Site Check;[reflexivity|..].
all:cbn [normal_prefix_effects]in Check;rewrite H in Check.
- apply IHPath;[eapply reached_child;[exact Site|apply dec_run;eassumption]|exact Check].
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath (reached_child _ _ _ _ _ _ Site (seq_right_run _ _ _ _ H0)) B).
exact(checked_normal_effect_body _ start addr C loop_control(fun _ _=>false)allow Calls
(loop_control_cell _ start addr) ltac:(intros;discriminate) _ A _ _ _ (reached_child _ _ _ _ _ _ Site (seq_left_run _ _ _)) H0 Logic.I).
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath (reached_child _ _ _ _ _ _ Site (continuation_run _ _ _ _ _ _ _ _ _ _ _ H0 H1 H2 H3)) B).
pose proof H0 as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ Site)in Look.
exact(Calls _ _ _ _ _ A Look _ _ _ (reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ _ _ _ _ H0)) H1).
Qed.
End Prefix.
End Qbs3.

Module QaJ5.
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
Import QasR Qbl QaA QT Q06 QU QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaBr Qeg Qbx Qcu QZ.
Definition sender_edit_body(balance:bool):=function_body(if balance then guestFn_set_account_balance else guestFn_increment_nonce).
Definition sender_edit_offset(balance:bool):N:=if balance then 8 else 0.
Definition sender_edit_value(balance:bool):exp 64:=if balance then Var Local(strlit "amount") else
Op asm.Add[panLang.Load One(increment(strlit "a")(n2w 0));Const(n2w 1)].
Definition sender_edit_store balance:=Store(increment(strlit "a")(n2w(sender_edit_offset balance)))(sender_edit_value balance).
Definition sender_edit_tail balance:=Seq account_copy_call(Seq(sender_edit_store balance)commit_balance).
Example sender_edit_shape balance:sender_edit_body balance=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](sender_edit_tail balance).
Proof. destruct balance;reflexivity. Qed.

Lemma scalar_op_width {F}(s:state 64 F) op args v:
eval s(Op op args)=Some v ->N.of_nat(List.length(flatten v))=1.
Proof.
cbn [eval];destruct(extra.OPT_MMAP _ _)as[ws|];[|discriminate].
destruct(list.EVERY _ _)eqn:E;[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[intros[= <-];reflexivity|discriminate].
Qed.
Definition sender_amount_width {F}(s:state 64 F) balance:=balance=true ->forall v,
FLOOKUP(locals s)(strlit "amount")=Some v ->N.of_nat(List.length(flatten v))<=4.
End QaJ5.

Module Qa1Q.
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
Import QasR Qbl QaA QT Q06 QU QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaBr Qeg Qbx Qcu QZ.
Import Qch QaJ5 Qcd Qck Qdz Qju Qan Qax QcK Qey Qaa Qac.
Import QbY Qaf QG.
Import list.
Definition balance_set_header(p:prog 64):=match p with
|DecCall _ _ f _ (Seq(Call _ cp _)(Seq(Store _ (Var Local k)) _))=>
bool_decide(f=strlit "get_account" /\cp=strlit "acct_copy" /\k=strlit "amount")
|_=>false end.
Definition balance_set_name(f:funname):=bool_decide(f=strlit "set_account_balance").
Example balance_set_tree:
forallb(declaration_origin balance_set_header balance_set_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent balance_set_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\
balance_set_header(sender_edit_body true)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_edit_amount {F}(start en:state 64 F)balance:
code start=guest_table ->reached QG.entry_call start(sender_edit_body balance)en ->sender_amount_width en balance.
Proof.
intros C At -> v V;destruct balance_set_tree as(Decl & Parents & Tag).
destruct(reached_incoming balance_set_header(fun _=>false) balance_set_name Decl Parents QG.entry_call start en (sender_edit_body true) C eq_refl eq_refl At Tag)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & (vs & A & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP guest_table(strlit "set_account_balance")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(sender_edit_body true,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Visit),Fn in Look;destruct(_ && _)%bool eqn:G in Look;[|discriminate Look].
apply Bool.andb_true_iff in G as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? addr ? ? As Ts];subst;inversion Ts as[|? amount ? ? Ty Nil];subst;inversion Nil;subst.
injection Look as <- _;change(FLOOKUP(FUPDATE_LIST FEMPTY [(strlit "addr",addr);(strlit "amount",amount)])(strlit "amount")=Some v)in V.
change(Some amount=Some v)in V;injection V as <-.
assert(Shape:shape_of amount=Comb[One;One;One;One])by(exact(eq_sym Ty)).
pose proof(length_flatten_eq_size_of_shape amount ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity.
Qed.
End Qa1Q.

Module QbIi.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qaf Qaa Qag Qbi QaO.
Import Qpz QyO Qdv Qai Qad ProtectedGlobal.
Import QxM Qbv Qcc QcS Qah Qbr Q0x Qao QfZ Qju Qcd Qck QcK Qdz.
Import Qbu QcI.
Import QH9 Qcy QbsU Qa0 QbH.




Definition top_edit_mark(balance:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(Dec k _ _ _) =>negb balance &&bool_decide(f=strlit "increment_nonce" /\k=strlit "bal")
|Seq(Call _ f _)(Seq Skip(DecCall k _ g _ _))=>balance &&bool_decide(f=strlit "set_account_balance" /\k=strlit "te" /\g=strlit "te_new")
|_=>false end.
Definition top_balance_site:=match first_before (top_edit_mark true)transaction_route_mark Qcy.launch_tail with Some p=>p|None=>Skip end.
Definition top_edit_site(balance:bool):=if balance then top_balance_site else Qcy.launch_tail.
Definition after_top_edit(balance:bool):=match top_edit_site balance with Seq _ q=>q|_=>Skip end.
End QbIi.

Module QaQP.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import QarC QcK Qck QaE QfE.
Import Qac QaN9 Qbnh QagC QdL.
Local Opaque guestAst receipt_prefix.
Definition direct_table_writer(f:funname):=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
End QaQP.

Module QbRL.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qaa Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qah Qbr Q0x Qao QfZ Qju Qcd Qck QcK Qdz.
Import QbsU QpK Qrn QqZ Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 Qaf QtN Qtg QbkP QbH QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv QZ.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 QeX Qad Qbu QcI.
Import QbRu Qno Qcs QaEU.
Import QaJ5 Qa1Q Q06.
Local Abbreviation lookup:=(function_body guestFn_get_account).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import QbIi Qbx Qac QaZ QaQP.
Definition sender_edit_tables {F}(en:state 64 F) balance bo off:=
(forall q u field holder tab key z v,reached(sender_edit_body balance)en lookup q ->reached lookup q setter u ->admission_field field ->
field_table_entry u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),z) ->
memory z(bo+n2w off)%w=memory u(bo+n2w off)%w) /\
(forall mid,reached(sender_edit_body balance)en commit_balance mid ->returning_cell_calls commit_balance mid (bo+n2w off)%w direct_table_writer).
Definition top_sender_tables {F}(start:state 64 F)bo off balance:=forall s en,
reached QG.entry_call start(top_edit_site balance)s ->
reached(top_edit_site balance)s(sender_edit_body balance)en ->sender_edit_tables en balance bo off.
End QbRL.

Module QcSF.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan Qju Qck QbR Qak Qav Qah Qaf Qaa Qag Qbi QaO.
Import QWJ Ql9 QyO Qap QbT Qij.
Example ordinary_init_exclusion:
forallb(excluded_entry ordinary_after_fresh_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b (s dest:state 64 F) p:
code s=guest_table ->ordinary_after_fresh_mark(Seq a b)=false ->excludes_site ordinary_after_fresh_mark before_digit_output_calls a=true ->ordinary_after_fresh_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import QcJ QhX Qad.
Theorem ordinary_prefix_workspace_origin {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
reached QG.entry_call s(transaction_after_fresh false)u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
exists ws,heap_ptr_at(startup_mpt_state s)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws).
Proof.
intros M Base Zero Path;set(p:=transaction_after_fresh false)in *.
assert(Mark:ordinary_after_fresh_mark p=true)by reflexivity.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_ordinary_workspaces first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)as Layout.
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_ordinary_workspaces (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_ordinary_workspaces (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_ordinary_workspaces workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
split;[exact Layout|exists ws;split;[|exact(Stable p u T6)]].
change(evaluate(mpt_ssz_start,c)=(None,d))in Ssz;change(evaluate(mpt_start,d)=(None,e))in Mpt.
assert(Eentry:entry=set_locals FEMPTY(dec_clock s))by reflexivity;unfold startup_mpt_state;rewrite <-Eentry;cbn [List.fold_left];rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
Qed.
End QcSF.

Module Qahi.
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
Import QG QJ QQ Ql9 QN QT Qab Qaa Qak Qav QU QVL Qao Qqh QWT Q0O QMp Qb6 Q0y Qbu QH9 QaL QVM QwV QlG QLa QaO Qai Qae Qad QXR Qat Qag QcW Qap Qaf ProtectedGlobal Qah.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").
Local Definition validation (f:funname) := bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks :
first_before mark price (transaction_after_fresh false)=Some sender_allocation /\
spine_slot price (strlit "sender") sender_body=true /\
read_only validation (before_mark price after_sender_recovery)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QcSF QjX QhR.
Theorem ordinary_admission_older_words input ctxt s0 k m p lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
exists alloc key,caller_path mark sender_allocation alloc(transaction_after_fresh false)m /\
heap_ptr_at alloc key /\has_word p(strlit "sender")key /\
forall a,w2n pl<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path Digit Sponge.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
destruct(split_caller_path mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(cut_binding_edge price admission_binding p alloc (strlit "sender") One (strlit "alloc") [Const(n2w 24)] sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(sender_key_binding _ _ (path_mapped _ _ _ _ M Ra) Edge
(fun hp=>sender_allocation_heap start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(spine_slot_sound _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(seq_prefix_step _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start after_sender_recovery post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(before_mark_state _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact validation_read_only).
pose proof(read_only_sound _ Env _ Read _ _ _ (proj1(path_mapped _ _ _ _ M Post)) Before)as Kept.
destruct(ordinary_prefix_workspace_origin start m M Base (declared_workspace_zero _ _ D) At)as(_ & ws & Hpws & W).
pose proof(reached_child _ _ _ _ _ _ A Edge)as Into.
assert(Stable:forall cmd u,reached sender_body (set_var (strlit "sender") v (set_locals (locals alloc) z)) cmd u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
{ intros cmd u Visit. rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key workspace_key post_workspace_function (transaction_after_fresh false)=true)
(reached_trans _ _ _ _ _ _ Into Visit))). exact W. }
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold has_word;rewrite Slot;exact Sender|]]].
intros a Above Below.
destruct(returning_initialized_sender_keeps_older_word start _ post lower hp key a ws M Base U P Rb Run
ltac:(pose proof(path_clock_bound _ _ _ _ E);lia) Sender Hptr ltac:(lia) ltac:(lia) Below
ltac:(specialize(Digit ws Hpws);lia) Stable)as(_ & Word).
rewrite(f_equal fst (eq_trans(eq_sym Data)Kept):memory p=memory post),Word,Mem;reflexivity.
Qed.

Import QRL QGp QhZ QbN Qas QdK QnM QfO Qms QbX Qdr QaC QZ QY QJv.
Theorem ordinary_admission_cells input ctxt s0 k first m p lower bs pl rows n bo arr cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start(transaction_after_fresh false)m ->lower<=clock p ->
caller_path price admission_binding p(transaction_after_fresh false)m ->
digit_workspace_before start pl ->w2n sponge_frontier<=w2n pl ->
mapped first ->encoded_descriptor_seed start first bo arr ->transaction_request_invariant bo arr pl rows n bs cells m ->
ordinary_fresh_tables bo arr pl rows n bs cells m ->(exists c,cells c) ->w2n bs+80<=w2n bo ->
gas_cell m bo 24=gas_cell first bo 24 ->
(forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off [48;56] ->gas_cell p pl off=gas_cell m pl off) /\
(forall off,List.In off [56;64] ->gas_cell p bo off=gas_cell m bo off).
Proof.
intros D start U P At Cut Path Digit Sponge Mf Seed Inv Fresh (c & C) Bs Ptr Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
destruct(ordinary_admission_older_words input ctxt s0 k m p lower pl D U P At Cut Path Digit Sponge)
as(alloc & key & Head & Hp & Sender & Word).
destruct(Fresh c C)as(tx & log & buf & dir & floor & Fl & Buf & Al & Tx & Group & Scan).
destruct(ordinary_sender_allocation_cells start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia) Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap C)as(PlWords & BoWords).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia) Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap)as(G & _).
destruct G as(h & os & fs & Heap & _ & _ & _ & Fit & _).
unfold heap_ptr_at in Hp,Heap;rewrite Hp in Heap;injection Heap as <-.
destruct Inv as((_h & sk & hdr & tab & _ & _ & _ & Order & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
split;intros off I;[rewrite <-(PlWords off I)|rewrite <-(BoWords off I)];
cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold gas_cell;apply Word;
rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Qahi.

Module QcSG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM.
Import QYt.
Import QZH Qfn.
Import Q4a QUo QTY.
Import QPn QXK.
Lemma no_list_iterations {F}(s t:state 64 F):
has_word s warm_index(n2w 0) ->has_word s(strlit "nal")(n2w 0) ->evaluate(listed_address_loop,s)=(None,t) ->t=s.
Proof.
intros I Nal;change(evaluate(While listed_address_guard address_row_body,s)=(None,t) ->t=s).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite(listed_address_test s 0 0 eq_refl eq_refl ltac:(lia) ltac:(vm_compute;reflexivity) I Nal);intros [= <-];reflexivity.
Qed.
End QcSG.

Module QaP0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Definition access_flag_only:=member_name[strlit "tx_has_access_list"].
Example access_flag_keeps_heap:forallb(entry_ok(strlit "heap_ptr")access_flag_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_environment_precedes_addresses {F}(start last:state 64 F) array:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start address_array_allocation last ->
heap_ptr_at last array ->exists te,has_word last(strlit "te")te /\w2n te+200<=w2n array.
Proof.
intros M Base At H;destruct environment_to_addresses as(U & Spine & Frame).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) At) as(en & Site & b & u & [= <-] & Edge & Tail).
pose proof(path_mapped _ _ _ _ M Site) as Me.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ en u U (proj1 Me) Edge) as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Call & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One))) by(vm_compute;reflexivity).
rewrite(proj1 Me) in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?st)=_=>destruct(new_transaction_environment st z ret (proj1 Me) Call) as(te & Ptr & -> & Next & Room) end.
destruct(transaction_environment_heap start en environment_allocation M Base eq_refl Site) as(h & Hp & _ & Fit & _).
change(heap_ptr_at en te) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;specialize(Room Fit).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st) in Tail end.
assert(Cb:code bound=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 Me)).
exists te;split;[unfold has_word;rewrite(lexical_slot environment_steps (binding_name "al_addrs") environment_tail address_array_allocation (strlit "te") bound last (proj2 U) Frame Cb Tail);apply bind_same|].
pose proof(lexical_prefix environment_steps (binding_name "al_addrs") (binding_name "al_addrs") environment_tail address_array_allocation bound last (proj2 U) Spine Cb Tail) as Pre.
destruct(before_mark_state _ _ _ _ _ Pre) as(endstate & Run & Eq).
pose proof(run_keeps_key _ _ access_flag_keeps_heap (before_mark(binding_name "al_addrs")environment_tail,bound) Cb eq_refl _ _ Run) as G.
pose proof(f_equal snd Eq) as Gl;change(globals endstate=globals last) in Gl;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr")) in G.
unfold heap_ptr_at in H,Next;rewrite Gl,H,Next in G;injection G as ->;exact Room.
Qed.
End QaP0.

Module QczS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM.
Import QYt.
Import QZH Qfn.
Import Q4a QUo QTY.
Import QgR QcSG QaP0.
Definition reservation_source_data {F}(start:state 64 F):=forall s array,
reached QG.entry_call start address_array_allocation s ->heap_ptr_at s array ->
exists n be key,has_word s(strlit "nal")(n2w n) /\(n+1)*8<dimword 64 /\
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=panSem.Word key /\w2n key+27<=w2n array /\
(0<n -> exists tx records,has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array array n).
End QczS.

Module QaFV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qaj Qgr Qci QY Ql1 QaC QaM Qn8 QrF QuY Qaa QN QkT Qau QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import QYN QZ Qqc Qa8 QaI Qat QsC.
Import QXK QaB QaZ QbQ Qfn QaL QdV QcM Qao Qcp.
Import panProps.
Import QUo QaM.
Import QPn QTX QTY Qba Qa0 QJ Qbq Qae Qad.
Local Opaque evaluate.

 
Definition keyed_rows {F}(s:state 64 F)(records:word 64)(n:N)(P:word 64->Prop):=
forall j,j<n ->exists k,memory s(indexed_word records(n2w j)24)=panSem.Word k /\P k.
Definition keyed_slots {F}(s:state 64 F)(array:word 64)(count:N)(P:word 64->Prop):=
forall j,j<count ->exists k,memory s(indexed_word array(n2w j)8)=panSem.Word k /\P k.

Lemma keyed_rows_frame {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(P:word 64->Prop):
decoded_address_inputs s tx records array tab n ->keyed_rows s records n P ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->keyed_rows t records n P.
Proof.
intros(_ & _ & Rows) K Keep j J;destruct(K j J)as(k & M & Pk);exists k;split;[|exact Pk].
rewrite Keep;[exact M|exact(proj1(Rows j J))].
Qed.

Lemma keyed_slots_extend {F}(s t:state 64 F)(tab array:word 64)(j:N)(key:word 64)(P:word 64->Prop):
w2n array+(j+1)*8<=w2n tab ->keyed_slots s array j P ->P key ->
memory t(indexed_word array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>indexed_word array(n2w j)8 ->memory t cell=memory s cell) ->
keyed_slots t array(j+1)P.
Proof.
intros End Old Pk W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(array_slot_number array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne];[exists key;auto|].
destruct(Old i ltac:(lia))as(k & V & K);exists k;split;[|exact K].
rewrite Keep;[exact V|intro Eq;pose proof(array_slot_number array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.

Theorem keyed_row_copies {F}(s t:state 64 F)(tx records array tab:word 64)(n j:N)(P:word 64->Prop):
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
decoded_address_inputs s tx records array tab n ->keyed_rows s records n P ->keyed_slots s array(j+1)P ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(address_row_body,s)=(None,t) ->
keyed_rows t records n P /\keyed_slots t array(j+2)P.
Proof.
intros T A I Rows KR KS J Room Run;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & _ & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
destruct(KR j J) as(key & Cell & Pk).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(W & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(keyed_rows_frame s u tx records array tab n P (conj C(conj Low All)) KR Below)|].
replace(j+2)with((j+1)+1)by lia;exact(keyed_slots_extend s u tab array(j+1)key P ltac:(lia) KS Pk W Frame).
Qed.

Theorem keyed_address_loop {F}(tx records array tab:word 64)(n:N)(P:word 64->Prop):forall j(s t:state 64 F),
has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
has_word s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
bounded_address_array s tab array(j+1) ->keyed_slots s array(j+1)P ->
evaluate(listed_address_loop,s)=(None,t) ->bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t A I Nl J Room Rows Old OldK Run.
assert(Fit:w2n tab<18446744073709551616) by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64) by(change(INT_MIN 64) with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i) by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia).
change(evaluate(While listed_address_guard address_row_body,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (listed_address_test s j n (Cast _ J)(Cast n ltac:(lia)) J Small I Nl) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;replace n with j by lia;exact(conj Old OldK). }
destruct Rows as[Z|(T & Rows & KR)];[lia|].
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(address_row_body,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row) as Ex;destruct r;try discriminate;contradiction. }
destruct(address_row_copies (dec_clock s) u tx records array tab n j T A I Rows Old Lt Room Row) as(Ru & Bu & Iu).
destruct(keyed_row_copies (dec_clock s) u tx records array tab n j P T A I Rows KR OldK Lt Room Row) as(KRu & KSu).
assert(Tu:has_word u(strlit "tx")tx) by(unfold has_word;rewrite(QaM.framed_sound (strlit "tx") address_row_body eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:has_word u(strlit "al_addrs")array) by(unfold has_word;rewrite(QaM.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:has_word u(strlit "nal")(n2w n)) by(unfold has_word;rewrite(QaM.framed_sound (strlit "nal") address_row_body eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row) as Dec;change(clock u<=clock s-1) in Dec.
replace(j+2) with(j+1+1) in Bu,KSu by lia.
exact(IH(clock u) ltac:(lia) (j+1) u eq_refl t Au Iu Nu ltac:(lia) Room(or_intror(conj Tu(conj Ru KRu))) Bu KSu Run).
Qed.

 
Theorem keyed_copied_address_array {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
has_word s(strlit "al_addrs")array ->has_word s(strlit "nal")(n2w n) ->
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->
w2n key+27<=w2n tab ->P key ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->
bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros A Nl Be Cell Low Pk Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(first_address_initialized s u tab array be key A Be Cell ltac:(lia) Low Put) as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Put) as(W0 & Keep).
assert(Z0:indexed_word array(n2w 0)8=array) by(unfold indexed_word;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
assert(FirstK:keyed_slots u array 1 P).
{ apply(keyed_slots_extend s u tab array 0 key P ltac:(lia));[intros j J;lia|exact Pk|rewrite Z0;exact W0|rewrite Z0;exact Keep]. }
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a) by(intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Ru:n=0 \/ has_word u(strlit "tx")tx /\decoded_address_inputs u tx records array tab n /\keyed_rows u records n P).
{ destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
split;[unfold has_word;rewrite Lu;exact T|split;[exact(decoded_address_frame s u tx records array tab n Rs Below)|exact(keyed_rows_frame s u tx records array tab n P Rs KR Below)]]. }
destruct(store_keeps_bindings _ _ _ _ Put) as(Lu & _).
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
apply(keyed_address_loop tx records array tab n P 0 st last);
[apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]|apply bind_same|
apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact Nl]]|
apply N.le_0_l|exact Room| |exact First|exact FirstK|exact E] end.
destruct Ru as[Zr|(T & Rs & KR)];[left;exact Zr|right;split;[|split;[exact Rs|exact KR]]].
apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]].
Qed.

Theorem keyed_reserved_addresses {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->(n+1)*8<dimword 64 ->
has_word s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->
w2n(heap_next array(n2w((n+1)*8)))<=w2n tab ->
(n=0 \/ has_word s(strlit "tx")tx /\decoded_address_inputs s tx records array tab n /\keyed_rows s records n P) ->
follows_route(binding_tail::address_copy_path)address_array_allocation s after_listed_rows t ->
bounded_address_array t tab array(n+1) /\keyed_slots t array(n+1)P.
Proof.
intros C H Fit Small Nl Be Cell Low Pk End Rows (q & u & [= <-] & Edge & Path).
destruct(address_array_reserved s u array n C H Fit Nl Small Edge) as(A & Room & Limit & Mem & G & L).
apply(keyed_copied_address_array u t tx records array tab n be key P);try assumption.
- unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- destruct Rows as[Zr|(T & Rs & KR)];[left;exact Zr|right].
split;[unfold has_word;rewrite L,FLOOKUP_UPDATE;exact T|split;[unfold decoded_address_inputs in *;rewrite Mem;exact Rs|unfold keyed_rows in *;rewrite Mem;exact KR]].
Qed.

Import QG Qaa Qaf QQ QgR QczS Qap.
Import Parameters.

 



Lemma decoded_inputs_mono {F}(s:state 64 F) tx records array tab tab' n:
decoded_address_inputs s tx records array tab n ->w2n tab<=w2n tab' ->decoded_address_inputs s tx records array tab' n.
Proof.
intros(C & Low & Rows) Le;split;[exact C|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B & k & K & L);split;[exact B|exists k;split;[exact K|lia]].
Qed.

 
End QaFV.

Module QczT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM.
Import QYt.
Import QZH Qfn.
Import Q4a QUo QTY.

Import QczS.
Import QaCY.
Definition reservation_row_widths {F}(start:state 64 F):=forall s tx n,
reached QG.entry_call start address_array_allocation s ->has_word s(strlit "tx")tx ->
has_word s(strlit "nal")(n2w n) ->0<n ->(n+1)*8<dimword 64 ->
located_widths s tx /\gas_cell s tx 216=panSem.Word(n2w n).
End QczT.

Module QaQQ.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY QaB Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qba QY QJD Qaj Qa0 Qbq Qci Qdb QbQ QDx QaCY QczT.
Definition access_count_test:=If(Cmp asm.NotEqual(Var Local(strlit "hal"))(panLang.Const(n2w 0)))
(Assign Local(strlit "nal")(header_load(strlit "tx")216)) Skip.
Definition access_flag_binding:=DecCall(strlit "hal")One(strlit "tx_has_access_list")[Var Local(strlit "tx")](Seq access_count_test address_array_allocation).
Definition initial_access_count:=Dec(strlit "nal")One(panLang.Const(n2w 0)) access_flag_binding.
Example access_count_route:unique_route[declaration_tail;binding_tail;seq_second](binding_name "al_addrs")initial_access_count address_array_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma zero_decl_edge {F} key body(s t:state 64 F):
child_run(Dec key One(panLang.Const(n2w 0))body)s body t ->t=set_var key(ValWord(n2w 0))s.
Proof. intro E;inversion E;subst;match goal with H:eval _ (panLang.Const _) = _ |- _=>injection H as <- end;reflexivity. Qed.
Theorem reached_access_count {F}(start s:state 64 F):
code start=guest_table ->reached QG.entry_call start address_array_allocation s ->
has_word s(strlit "nal")(n2w 0) \/ exists tx n,has_word s(strlit "tx")tx /\has_word s(strlit "nal")n /\gas_cell s tx 216=panSem.Word n.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ access_count_route C At)as(en & Seen & b & a & [= <-] & D & f & u & [= <-] & Call & q & last & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ C _ _ Seen)as Ce.
pose proof(zero_decl_edge _ _ _ _ D)as ->.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ (proj2 access_count_route) (Ce:code(set_var (strlit "nal") (ValWord(n2w 0)) en)=guest_table) Call)as(pc & ls & rt & val & z & _ & _ & ->).
assert(Ne:access_count_test<>address_array_allocation)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(second_statement_edge access_count_test address_array_allocation _ _ Ne Edge)as Run.
unfold access_count_test in Run;destruct(if_or_skip _ _ _ _ Run)as[(w & _ & _ & SetRun)| ->].
- destruct(assignment_state _ _ _ _ SetRun)as(v & Read & ->);destruct(scalar_load_word _ _ _ Read)as(n & ->).
destruct(local_field_pointer _ _ _ _ Read)as(tx & Tx & Cell).
right;exists tx,n;split;[unfold has_word in Tx|-*;cbn [set_var set_locals locals] in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply bind_same|exact Cell]].
- left;unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaQQ.

Module QaP1.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY QaB Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qba QY QJD Qaj Qa0 Qbq Qci Qdb QbQ QDx QaCY QczT.

Import Qad QTA Qgr QXa Qay Qae QUo QaQQ.
Lemma row_start_before_width p j:16<=w2n(row_field p j) ->
w2n(indexed_word p j 24)+16=w2n(row_field p j).
Proof.
intro H;assert(E:indexed_word p j 24=(row_field p j-n2w 16)%w)by(unfold indexed_word,row_field;stack_removeProof.wring).
rewrite E,word_sub_w2n by(apply WORD_LS;exact H);change(w2n(n2w 16:word 64))with 16;lia.
Qed.
Theorem located_access_geometry {F}(s:state 64 F) tx n array:
located_widths s tx ->heap_ptr_at s array ->gas_cell s tx 216=panSem.Word n ->0<w2n n ->
exists p,gas_cell s tx 208=panSem.Word p /\w2n(tx+n2w 208)%w+8<=w2n array /\
w2n n<=123032918 /\forall j,w2n j<w2n n ->w2n(indexed_word p j 24)+8<=w2n array.
Proof.
intros(p & count & ws & Addr & Number & _ & _ & _ & (hp & fp & sp & (H & _) & (_ & Top & _) & TxFit & End) & Low) Hp Num Pos.
rewrite Num in Number;injection Number as <-.
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
change scratchStart with 2952790016 in Top.
assert(Small:w2n n<=123032918).
{ destruct(N.le_gt_cases (w2n n) 123032918)as[Yes|Big];[exact Yes|].
pose proof(End (n2w 0) Pos)as First.
pose proof(End (n2w 123032918) Big)as TooFar.
assert(Step:row_field p (n2w 123032918)=(row_field p(n2w 0)+n2w 2952790032)%w)
by(unfold row_field;stack_removeProof.wring).
rewrite Step,frame_slot_offset in TooFar by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists p;split;[exact Addr|split;[rewrite frame_slot_offset by(pose proof(w2n_lt array);lia);lia|split;[exact Small|]]].
intros j J;pose proof(Low j J)as L;pose proof(End j J)as U;pose proof(row_start_before_width p j ltac:(lia));lia.
Qed.
End QaP1.

Module Qah2.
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
Import Qaj QN QT Qaa.
Open Scope N_scope.
Import Qdf QE3 Qgg QaU QU QaL Qao Qa5 Qcy QJ Qt1.
Local Opaque evaluate guest_table.
Import QaB QbQ QaZ QaA.
Import Q4W Q4X Qkv Q0f QZ QQ Qeo Qag Qce Qfn Qmc QbW Qbs.
Import Qci Qgr QY Qcu.
Import Parameters SourceSemantics.

Import Qg8 Q0J QSh Qae Qat Qcp QgK QaW QbW.
Import Q3G.
Import Q6I QTA Qa8 QaI QaC Q3c.
Import QgX QgQ QqH QS4 QfP Qay QMd QOe Qau QG4.
Import Q2l QZn QpG Qbp.
Import Qk7.
Import Q7j Q58.
Import QZo.
Import QbhW QcS Qfo QlJ Qa9 Qgr ProtectedGlobal QaM QU QdV.
Import QbV8 QXa Q73 QbK.
Import QbLz QbGV QaCY QkJ.
Import Qb2s Qkc.
Import QaP1 QaFV.

 
Definition located_keys {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
located_widths s tx /\forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.

Lemma row_key_cell_bounds {F}(s:state 64 F) tx p n j:
located_widths s tx ->gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->j<w2n n ->
exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
w2n tx+384<=w2n(indexed_word p(n2w j)24) /\w2n(indexed_word p(n2w j)24)+8<=w2n hp.
Proof.
intros(p' & n' & ws & B & Count & _ & _ & _ & (hp & fp & sp & Ptr & Ok & _ & Region) & Above) P N J.
rewrite P in B;injection B as <-;rewrite N in Count;injection Count as <-.
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Above _ Jw)as A;pose proof(Region _ Jw)as R.
pose proof(row_start_before_width p(n2w j) ltac:(clear -A;lia))as RS.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ok|split;lia]].
Qed.







Lemma same_located_keys {F}(s t:state 64 F) tx P:memory_globals t=memory_globals s ->
located_keys s tx P ->located_keys t tx P.
Proof.
intros MG(L & K);split;[exact(same_located_widths s t tx MG L)|].
unfold keyed_rows,gas_cell in *;rewrite(f_equal fst MG:memory t=memory s);exact K.
Qed.
End Qah2.

Module Qcm2.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qaa Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qah Qbr Q0x Qao QfZ Qju Qcd Qck QcK Qdz.
Import QbsU QpK Qrn QqZ Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 Qaf QtN Qtg QbkP QbH QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv QZ.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 QeX Qad Qbu QcI.
Import QbRu Qno Qcs QaEU.
Import Qb3K QoR.
Import QbDG.
Import Qcy QbiJ Qbs3 QH9 QlG.
Definition nonce_prefix_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "increment_nonce")|_=>false end.
End Qcm2.

Module Qccg.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qaf Qaa Qag Qbi QaO.
Import Qpz QyO Qdv Qai Qad ProtectedGlobal.
Import QxM Qbv Qcc QcS Qah Qbr Q0x Qao QfZ Qju Qcd Qck QcK Qdz.
Import Qbu QcI.
Import QZ QbIi Qzr Qxb QIT QaZ.
Definition environment_setup_mark(p:prog 64):=match p with
|DecCall k _ f [] (Seq(Store _ (Var Local n)) _)=>bool_decide(k=strlit "te" /\f=strlit "te_new" /\n=strlit "sender")
|_=>false end.
Example environment_after_block:
forallb(cut_entry alloc_output_mark environment_setup_mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark environment_setup_mark before_block_output QG.entry_call=true /\
before_cut alloc_output_mark environment_setup_mark before_block_output environment_allocation=false /\
forallb(excluded_entry environment_setup_mark Qcd.writer_family)(functions guestAst)=true /\
excludes_site environment_setup_mark Qcd.writer_family allocate_output=true /\
forallb(excluded_entry environment_setup_mark clear_family)(functions guestAst)=true /\excludes_site environment_setup_mark clear_family clear_output=true /\
environment_setup_mark output_init=false /\environment_setup_mark(Seq clear_output output_tail)=false /\environment_setup_mark environment_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qccg.

Module QbIj.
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
Import QG QJ Qaf Qab QQ Qat QN QT QU Qbu QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY QaB Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition access_count_binding:=match record_store_prefix 6 (strlit "te") 200 transaction_route_mark environment_tail with Some q=>q|None=>Skip end.
Example environment_count_cut:
record_store_prefix 6 (strlit "te") 200 transaction_route_mark environment_tail=Some access_count_binding /\
first_before(binding_name "al_addrs")transaction_route_mark access_count_binding=Some address_array_allocation /\
normal_prefix_effects(binding_name "al_addrs")(returning_tree(fun _=>false)8) access_count_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbIj.

Module QaMG.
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
Import QG QJ Ql9 Qaa QU Qao Qqh QMp QH9 QlG QaL Qa0 QdC Qwl QoR Qahi QjX Qap QaO Qai Qay QaCY QaFV Qah2 Qgr QQ QN QT Qav QY QXa Qak Qab Qad QZ QIy Ql4.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 
Definition keyed_table {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=
forall p n,gas_cell s tx 208=panSem.Word p ->gas_cell s tx 216=panSem.Word n ->keyed_rows s p(w2n n)P.







 



 
End QaMG.

Module QaIO.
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
Import Qax Qbc QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qbq Qae QbP Qau.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qbr Q0x Qju Qcd Qck QcK Qdz.
Import QpK Qrn Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 QtN Qtg QbkP QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 Qad.
Import QbRu Qno Qcs QaEU.
Import Qb3K QoR.
Import QbDG.

Import QaJ5 Qa1Q Q06.
Import Qbx Qac QaQP.
Import QbRL.

Import Qcy QbsU Qa0 QbH.
Import QbIi Qxb QIT QaZ.
Import Qab QQ Qat QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY Qao.
Import QJ QG QN QT Qaf Qbu QaB QU.
Import alignment.
Import QH9.
Import Qa6X QQ QZ QaZ QaL Qaa.
Import Base.
Import Qf8 Qag Qce QJ QT QN.
Import Qaf.
Import QeX.
Import QdL Qax.
Import Qaar QjN Qdj.
Import Qg9 Qan QbY QzK QU.
Import QGV Qa0 Qbm QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qan QbY Qcn QaR QeV QG Qao.
Import Qcl QgT.
Import QgN QaV QeW Qcy.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay QgQ Qm5 Qaj Qa9 QQ Qnf Qbi Qbp.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Import QER QdO QdB Qe8 Qg7 Qe9 QcH Qft QaD Qb9 QsL QaJ Qi8 QcF QZ QcU Qjb.
Import Qagy.
Import QaL Qbu QJ Qag.
Import QeX QqZ Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ Ql9 Qaa QU Qao Qqh QMp QaL Qa0 QdC Qwl QoR Qahi QjX Qap QaO Qai Qay QaCY QaFV Qah2 Qgr QQ QN QT Qav QY QXa Qak Qab Qad QZ QIy Ql4.
Import Qcm2 QbIi QbRL Qccg QbIj QbDG QbiJ Qbgw Qbx Qxb Qb6 Qbs3 QaMG.
Import Qzr QTY QNg QH9 QlG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition array_mark:=binding_name "al_addrs".
Example array_cut_shapes:
first_before nonce_prefix_mark array_mark after_price_account=Some Qcy.launch_tail /\
first_before(top_edit_mark true)array_mark(after_top_edit false)=Some(top_edit_site true) /\
record_store_prefix 6(strlit "te")200 array_mark environment_tail=Some access_count_binding /\
first_before array_mark array_mark access_count_binding=Some address_array_allocation /\
array_mark admission_binding=false /\array_mark post_price_account=false /\array_mark address_array_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example after_edit_shape:after_top_edit true=Seq Skip environment_allocation /\
environment_allocation=DecCall(strlit "te")One(strlit "te_new")[]environment_tail.
Proof. split;reflexivity. Qed.




Local Abbreviation lookup:=(function_body guestFn_get_account).




Example price_array_shapes:
after_check=Seq Skip post_price_blob /\
post_price_blob=DecCall(strlit "tx_blob_gas_used")One(strlit "calculate_total_blob_gas")[Var Local(strlit "tx")]post_price_account /\
post_price_account=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]after_price_account /\
array_mark post_price_blob=false /\array_mark environment_allocation=false /\
Qcy.launch_tail=top_edit_site false.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
End QaIO.

Module QaL3.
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
Import Qax Qbc QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qbq Qae QbP Qau.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qbr Q0x Qju Qcd Qck QcK Qdz.
Import QpK Qrn Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 QtN Qtg QbkP QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 Qad.
Import QbRu Qno Qcs QaEU.
Import Qb3K QoR.
Import QbDG.

Import QaJ5 Qa1Q Q06.
Import Qbx Qac QaQP.
Import QbRL.

Import Qcy QbsU Qa0 QbH.
Import QbIi Qxb QIT QaZ.
Import Qab QQ Qat QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY Qao.
Import QJ QG QN QT Qaf Qbu QaB QU.
Import alignment.
Import QH9.
Import Qa6X QQ QZ QaZ QaL Qaa.
Import Base.
Import Qf8 Qag Qce QJ QT QN.
Import Qaf.
Import QeX.
Import QdL Qax.
Import Qaar QjN Qdj.
Import Qg9 Qan QbY QzK QU.
Import QGV Qa0 Qbm QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qan QbY Qcn QaR QeV QG Qao.
Import Qcl QgT.
Import QgN QaV QeW Qcy.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay QgQ Qm5 Qaj Qa9 QQ Qnf Qbi Qbp.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Import QER QdO QdB Qe8 Qg7 Qe9 QcH Qft QaD Qb9 QsL QaJ Qi8 QcF QZ QcU Qjb.
Import Qagy.
Import QaL Qbu QJ Qag.
Import QeX QqZ Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ Ql9 Qaa QU Qao Qqh QMp QaL Qa0 QdC Qwl QoR Qahi QjX Qap QaO Qai Qay QaCY QaFV Qah2 Qgr QQ QN QT Qav QY QXa Qak Qab Qad QZ QIy Ql4.
Import Qcm2 QbIi QbRL Qccg QbIj QbDG QbiJ Qbgw Qbx Qxb Qb6 Qbs3 QaMG.
Import Qzr QTY QNg QH9 QlG.
Import QaIO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition row_key_band {F}(s:state 64 F)(tx top:word 64):=w2n tx+400<=w2n top /\
forall q n,gas_cell s tx 208=panSem.Word q ->gas_cell s tx 216=panSem.Word n ->
forall j,j<w2n n ->w2n(indexed_word q(n2w j)24)+8<=w2n top.

Example environment_tx_slot:spine_slot array_mark(strlit "tx")environment_allocation=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem environment_to_array_cell {F}(start e u:state 64 F) a hp:
mapped start ->reached QG.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
heap_ptr_at e hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->memory u a=memory e a.
Proof.
intros M R9 P9 H9 Lo9 Hi9.
destruct array_cut_shapes as(_ & _ & Rs & Fn3 & _ & _ & N3).
destruct price_array_shapes as(_ & _ & _ & _ & N5 & _).
destruct after_edit_shape as(_ & E10).
pose proof(path_code _ _ (proj1 M) _ _ R9)as Cp.
rewrite E10 in P9,R9;rewrite E10 in N5.
destruct(cut_binding_edge _ _ _ _ _ _ _ _ _ N5 P9)as(pc9 & ls9 & rt9 & v9 & z9 & Ent9 & Run9 & Edge9 & P10).
pose proof Ent9 as(vs9 & _ & L9 & _).
assert(Fn9:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body e _ _ _ _ _ _ _ _ Cp Fn9 L9)as ->.
destruct(new_environment_heap_prefix(set_locals ls9(dec_clock e))z9 v9 Cp Run9)as(ptr & Pp & -> & Older).
change(heap_ptr_at e ptr)in Pp;unfold heap_ptr_at in Pp,H9;rewrite H9 in Pp;injection Pp as <-.
assert(K9:memory z9 a=memory e a)by(apply Older;[change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia|lia]).
pose proof(reached_child _ _ _ _ _ _ R9 Edge9)as R10.
lazymatch type of P10 with caller_path _ _ _ _ ?st=>set(b10:=st)in * end.
assert(Te:has_word b10(strlit "te")hp)by(unfold b10,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(before_mark_state _ _ _ _ _ P10)as(t11 & Ev11 & MG).
assert(Lt:w2n a<w2n hp)by lia.
assert(Fit:w2n hp+200<dimword 64)by(change(w2n hp+200<18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia).
destruct(record_store_prefix_word _ _ _ _ _ _ Rs b10 t11 hp a (path_mapped _ _ _ _ M R10) Te Lt Fit Ev11)
as(mid & Visit & Tail & _ & _ & Words).
destruct environment_count_cut as(_ & _ & Check12).
destruct(normal_cut_prefix _ _ _ _ Fn3 mid t11 Tail)as(u12 & last & Path12 & Rem & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R10 Visit))as C11.
assert(No12:returning_cell_calls access_count_binding mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(normal_prefix_word _ _ _ mid a _ _ _ _ C11 (returning_tree_sound _ _ mid a C11 No12 8) Path12 (reached_root _ _) Check12)as K12.
assert(Last:last=u12).
{ assert(Bm:before_mark array_mark address_array_allocation=Skip)by(destruct address_array_allocation;cbn[before_mark];rewrite N3;reflexivity).
rewrite Bm,evaluate_eqn in Rem;cbn[evaluate_body]in Rem;injection Rem as <-;reflexivity. }
subst last.
transitivity(memory t11 a);[exact(f_equal(fun mm=>mm a)(eq_sym(f_equal fst MG)))|].
rewrite Mem,K12,Words;exact K9.
Qed.

Theorem environment_array_keys {F}(start e u:state 64 F) tx top P:
mapped start ->reached QG.entry_call start environment_allocation e ->
caller_path array_mark address_array_allocation u environment_allocation e ->
has_word e(strlit "tx")tx ->keyed_table e tx P ->row_key_band e tx top ->
(exists hp,heap_ptr_at e hp /\w2n top<=w2n hp /\w2n hp<=w2n heap_limit) ->
has_word u(strlit "tx")tx /\keyed_table u tx P.
Proof.
intros M R Pa Tx K(Top & Band)(hp & H & Th & Hl).
assert(Kept:forall a,w2n a+8<=w2n top ->memory u a=memory e a).
{ intros a A;exact(environment_to_array_cell start e u a hp M R Pa H ltac:(lia) Hl). }
split;[unfold has_word in *;rewrite(spine_slot_sound _ _ _ _ _ _ Pa environment_tx_slot);exact Tx|].
assert(Hd:forall d,d<=216 ->gas_cell u tx d=gas_cell e tx d).
{ intros d Dd;unfold gas_cell;apply Kept;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
intros q n Bq Bn;rewrite Hd in Bq,Bn by lia.
intros j J;destruct(K q n Bq Bn j J)as(kk & Mk & Pk);exists kk;split;[|exact Pk].
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Band q n Bq Bn (w2n(n2w j:word 64)) Jw)as Bj;rewrite n2w_w2n in Bj.
rewrite(Kept _ Bj);exact Mk.
Qed.
End QaL3.

Module Q8u.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qaa Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qah Qbr Q0x Qao QfZ Qju Qcd Qck QcK Qdz.
Import QbsU QpK Qrn QqZ Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 Qaf QtN Qtg QbkP QbH QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv QZ.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 QeX Qad Qbu QcI.
Import QbRu Qno Qcs QaEU.
Import QfE QaE Qbnh QaJ5 Q06 Qass Qbbc QBQ QoG Qfx QaEN QaQP Qac.





Theorem price_journal_and_key {F}(start c:state 64 F)lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start admission_binding c ->
lower<=clock c ->FLOOKUP(globals c)(strlit "bo")=Some(ValWord bo) ->
exists key log,w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\
forall p u,reached admission_binding c p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M B Prior Saved Root Time Name.
destruct(observed_block_allocation _ _ start c lower admission_after_record M B Prior Saved Root Time)as(b & init & Bo & At & Heap & Path).
rewrite Name in Bo;injection Bo as <-.
destruct(journal_before_block_output start init bo M B At Heap)as(key & log & L & H & Stable).
exists key,log;split;[exact L|split;[exact H|]];intros p u U;exact(Stable _ _ (reached_trans _ _ _ _ _ _ Path U)).
Qed.
End Q8u.

Module Qbz2.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QeZ Qbl Qag Qbt Qt5 QeR QbC Qbo QbK.
Import Qqw Qf2 Qju QaP Qga.
Import Qcl.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Import Qbgj QaMw QjU QbvZ QarC Qbv.
Import QavN.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda QU Qa9 QaG Qf3.
Import Qwh QbS Qwp QrU Qai QbJ Qsw QfH Qqf.
Import Qw9 QJ9 Qa5 Qay QZI QaL Qbu Qdv Qab Qdz QakP Qch.
Import QacN Qarc QyS Qaj2 QT1 Qbnh QapX QagC QdL Qae QpL Qb6 Qbm QtA.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Import words alignment.
Import QT QN QJ Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ QU QaG Qf3 Qbm.
Import Qwj QapX Qij QcK Qck Qcd.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import alist.
Import option.

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey Qbx QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QbG QcN QES Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
 
Import QfE QaN9.
Import Qja Qk7 Qbx Qdv Qay Qcd QbG QZ.
Import QLz QbC4 Qpz QlE.
Import SourceSemantics.
Definition ancestor_one_site(p:prog 64):=match p with panLang.Call _ f [Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)|_=>false end.
Example ancestor_after_block_record:
forallb(cut_entry alloc_output_mark ancestor_one_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark ancestor_one_site before_block_output QG.entry_call=true /\
before_cut alloc_output_mark ancestor_one_site before_block_output history_ancestor_call=false /\
forallb(excluded_entry ancestor_one_site Qcd.writer_family)(functions guestAst)=true /\
excludes_site ancestor_one_site Qcd.writer_family allocate_output=true /\
forallb(excluded_entry ancestor_one_site clear_family)(functions guestAst)=true /\excludes_site ancestor_one_site clear_family clear_output=true /\
ancestor_one_site output_init=false /\ancestor_one_site(Seq clear_output output_tail)=false /\ancestor_one_site history_ancestor_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem history_ancestor_preserves_block input ctxt s0 k s t lower bo off:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start history_ancestor_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(history_ancestor_call,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros D start M B Prior Saved At Time Bo Small Run.
destruct(observed_block_allocation ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path);rewrite Bo in G;injection G as <-.
destruct(initialized_state_record_before_output input ctxt s0 k initial bo D M Located Alloc)as(bs & Older & Keep).
destruct(block_record_at_observer ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(ancestor_return_frame en z bs (n2w 1) (bo+n2w off)%w v (Keep _ _ Path) eq_refl
ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia) Exec)) end.
Qed.
End Qbz2.

Module QaRG.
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
Import Qax Qbc QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qbq Qae QbP Qau.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qbr Q0x Qju Qcd Qck QcK Qdz.
Import QpK Qrn Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 QtN Qtg QbkP QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 Qad.
Import QbRu Qno Qcs QaEU.
Import Qb3K QoR.
Import QbDG.

Import QaJ5 Qa1Q Q06.
Import Qbx Qac QaQP.
Import QbRL.

Import Qcy QbsU Qa0 QbH.
Import QbIi Qxb QIT QaZ.
Import Qab QQ Qat QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY Qao.
Import QJ QG QN QT Qaf Qbu QaB QU.
Import alignment.
Import QH9.
Import Qa6X QQ QZ QaZ QaL Qaa.
Import Base.
Import Qf8 Qag Qce QJ QT QN.
Import Qaf.
Import QeX.
Import QdL Qax.
Import Qaar QjN Qdj.
Import Qg9 Qan QbY QzK QU.
Import QGV Qa0 Qbm QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qan QbY Qcn QaR QeV QG Qao.
Import Qcl QgT.
Import QgN QaV QeW Qcy.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay QgQ Qm5 Qaj Qa9 QQ Qnf Qbi Qbp.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Import QER QdO QdB Qe8 Qg7 Qe9 QcH Qft QaD Qb9 QsL QaJ Qi8 QcF QZ QcU Qjb.
Import Qagy.
Import QaL Qbu QJ Qag.
Import QeX QqZ Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG Qaa QU Qao Qqh QMp Qwl QoR QaO Qai QaCY QaFV Qah2 Qgr QQ QN QT QY QXa Qab Qad QZ Ql4.
Import Qcm2 QbIi QbRL Qccg QbIj QbDG QbiJ Qbgw Qbx Qxb Qb6 Qbs3 QaMG.
Import Qzr.
Import QaIO QaL3 Qahi Q0O QWT Qf2 Qnl QpL QhR Qak Qav QjX Qap Qcv QbR.

Import QIy Ql9 QcB Qob Qdv Q8u QbsU QcI QdC Qa0 QJ QfZ Qcd Qah QNg QH9 QlG QaL QTY Q06 Qay QiE QgY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.










Definition allocation_route:=spine_route array_mark tx_body.



 
End QaRG.

Module QaB1.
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
Import QbH Quh Qbz2 QaYY QdC Qah Qni Qoo Qb3 Qa0 QG QQ QN QT QJ QaO Qai Qab QfZ Qaa Qag Qa5.
Import alignment.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QeZ Qbl Qag Qbt Qt5 QeR QbC Qbo QbK.
Import Qqw Qf2 Qju QaP Qga.
Import Qcl.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Import Qbgj QaMw QjU QbvZ QarC Qbv.
Import QavN.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda QU Qa9 QaG Qf3.
Import Qwh QbS Qwp QrU Qai QbJ Qsw QfH Qqf.
Import Qw9 QJ9 Qa5 Qay QZI QaL Qbu Qdv Qab Qdz QakP Qch.
Import QacN Qarc QyS Qaj2 QT1 Qbnh QapX QagC QdL Qae QpL Qb6 Qbm QtA.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Import words alignment.
Import QT QN QJ Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ QU QaG Qf3 Qbm.
Import Qwj QapX Qij QcK Qck Qcd.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import alist.
Import option.

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QcN QES Qaa Qah.
Import Qpz QfE QaN9.
Import Qja Qk7 Qbx Qdv Qay Qcd QbG QZ.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QeZ Qbl Qag Qbt Qt5 QeR QbC Qbo QbK.
Import Qqw Qf2 Qju QaP Qga.
Import Qcl.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Import Qbgj QaMw QjU QbvZ QarC Qbv.
Import QavN.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda QU Qa9 QaG Qf3.
Import Qwh QbS Qwp QrU Qai QbJ Qsw QfH Qqf.
Import Qw9 QJ9 Qa5 Qay QZI QaL Qbu Qdv Qab Qdz QakP Qch.
Import QacN Qarc QyS Qaj2 QT1 Qbnh QapX QagC QdL Qae QpL Qb6 Qbm QtA.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Import words alignment.
Import QT QN QJ Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ QU QaG Qf3 Qbm.
Import Qwj QapX Qij QcK Qck Qcd.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import alist.
Import option.

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QcN QES Qaa Qah.
Import QfE QaN9.
Import Qja Qk7 Qbx Qdv Qay Qcd QbG QZ.
Import QLz QbC4 Qpz QlE.
Import SourceSemantics.
Import QaYY Qbz2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem block_fresh_preserves_older {F}(start s t:state 64 F) lower bo x:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start block_fresh_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->
evaluate(block_fresh_call,s)=(None,t) ->memory t x=memory s x.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(block_record_at_observer block_fresh_site block_fresh_call start s lower fresh_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:guest_arenas s).
{ eapply(paired_source_arena block_fresh_site start s block_fresh_call lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v x Ms Exec hp fp sp Ptr Ord ltac:(lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.

Theorem history_ancestor_preserves_older input ctxt s0 k s t lower x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->reached QG.entry_call start history_ancestor_call s ->lower<=clock s ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
evaluate(history_ancestor_call,s)=(None,t) ->memory t x=memory s x.
Proof.
intros D start M B Prior Saved At Time Small Run.
destruct(observed_block_allocation ancestor_one_site history_ancestor_call start s lower ancestor_after_block_record M B Prior Saved At Time)
as(b & initial & G & Located & Alloc & Path).
destruct(initialized_state_record_before_output input ctxt s0 k initial b D M Located Alloc)as(bs & Older & Keep).
pose proof(Small bs (Keep _ _ Path))as Bx.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_local_call s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(state_frame t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(ancestor_return_frame en z bs (n2w 1) x v (Keep _ _ Path) eq_refl Bx Exec)) end.
Qed.

 
Theorem systems_loop_word input ctxt s0 k initial lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->
exists b,reached QG.entry_call start first_system_site b /\
follows_route systems_to_loop first_system_site b (Seq tx_loop tx_loop_tail)initial /\
forall x bo,(forall p u v,early_system p=true ->reached first_system_site b p u ->reached QG.entry_call start p u ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v x=memory u x) ->
(forall s bs,reached first_system_site b history_ancestor_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->
FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->memory initial x=memory b x.
Proof.
intros D start M B U P Site Time.
destruct(systems_before_loop start initial M Site)as(b & At & Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route (proj1 system_effects_checked) C Path)as Way.
exists b;split;[exact At|split;[exact Path|]].
intros x bo Sys Anc Bo Small.
assert(Same:forall (s t:state 64 HostMemory.HostMemory),memory_globals s=memory_globals t ->memory s x=memory b x ->memory t x=memory b x).
{ intros s t E Old;rewrite <-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(loop_prefix_effects _ b initial _ _ _ (fun s=>memory s x=memory b x) Same _ Way (proj2 system_effects_checked) C (reached_root _ _))eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite <-Old.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(classify_loop_effect p Mark)as[->|[->|Early]].
- eapply block_fresh_preserves_older;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
- exact(history_ancestor_preserves_older input ctxt s0 k s t lower x D M B U P Visit ltac:(lia) (fun bs H=>Anc s bs R H) Step).
- exact(Sys p s t Early R Visit Step ltac:(lia)).
Qed.
End QaB1.

Module QaRH.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae QbP Qau Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qaf Qaa Qag Qbi QaO.
Import Qpz QyO Qdv Qai Qad ProtectedGlobal.
Import QxM Qbv Qcc QcS Qah Qbr Q0x Qao QfZ Qju Qcd Qck QcK Qdz.
Import Qbu QcI.
Import QTY QTX QZ QbHx QaB QbiJ QlG Qqp QbP Qba.
Example address_allocation_after_record:
forallb(cut_entry alloc_output_mark (binding_name "al_addrs") before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark (binding_name "al_addrs") before_block_output QG.entry_call=true /\
before_cut alloc_output_mark (binding_name "al_addrs") before_block_output address_array_allocation=false /\
forallb(excluded_entry (binding_name "al_addrs") Qcd.writer_family)(functions guestAst)=true /\
excludes_site (binding_name "al_addrs") Qcd.writer_family allocate_output=true /\
forallb(excluded_entry (binding_name "al_addrs") clear_family)(functions guestAst)=true /\excludes_site (binding_name "al_addrs") clear_family clear_output=true /\
(binding_name "al_addrs") output_init=false /\(binding_name "al_addrs")(Seq clear_output output_tail)=false /\(binding_name "al_addrs") address_array_allocation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaRH.

Module QaOl.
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
Import Qax Qbc QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qbq Qae QbP Qau.
Import Qa1 QcW QhR QcJ QbG Qob QaP QgR Qan QbR Qak Qav Qag Qbi QaO.
Import Qpz QyO Qai ProtectedGlobal.
Import QxM Qbv Qcc QcS Qbr Q0x Qju Qcd Qck QcK Qdz.
Import QpK Qrn Qdj Qch QaqQ.
Import QwH QgN Qpq Qaj2 QaV QbY Qa9 QtN Qtg QbkP QarK.
Import QyS Qwj QsU QeJ QdG QaG Qaer QaoI Qvl.
Import QrU Qwp Qw9 Qarc QapX QfH Qqf Qay QbS QpL Qsw Qwh Qdv.
Import QbzQ QbMt Qqm Qfd Qg9 Qa5 Qad.
Import QbRu Qno Qcs QaEU.
Import Qb3K QoR.
Import QbDG.

Import QaJ5 Qa1Q Q06.
Import Qbx Qac QaQP.
Import QbRL.

Import Qcy QbsU Qa0 QbH.
Import QbIi Qxb QIT QaZ.
Import Qab QQ Qat QcI QbiJ QH9 QaL QlG Qbs3 QeX QqZ Qah QfZ Qaa QZ Qbgw Qzr QTY Qao.
Import QJ QG QN QT Qaf Qbu QaB QU.
Import alignment.
Import QH9.
Import Qa6X QQ QZ QaZ QaL Qaa.
Import Base.
Import Qf8 Qag Qce QJ QT QN.
Import Qaf.
Import QeX.
Import QdL Qax.
Import Qaar QjN Qdj.
Import Qg9 Qan QbY QzK QU.
Import QGV Qa0 Qbm QG.
Import Qac.
Import finite_map alist.
Import QN QT Qax Qan QbY Qcn QaR QeV QG Qao.
Import Qcl QgT.
Import QgN QaV QeW Qcy.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay QgQ Qm5 Qaj Qa9 QQ Qnf Qbi Qbp.
Import Qlc Qh0 Qdf.
Import QaI Qad Qbcy Qls QaU QaC Qdk Qae.
Import QER QdO QdB Qe8 Qg7 Qe9 QcH Qft QaD Qb9 QsL QaJ Qi8 QcF QZ QcU Qjb.
Import Qagy.
Import QaL Qbu QJ Qag.
Import QeX QqZ Qah QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG Qaa QU Qao Qqh QMp Qwl QoR QaO Qai QaCY QaFV Qah2 Qgr QQ QN QT QY QXa Qab Qad QZ Ql4.
Import Qcm2 QbIi QbRL Qccg QbIj QbDG QbiJ Qbgw Qbx Qxb Qb6 Qbs3 QaMG.
Import Qzr.
Import QaIO QaL3 Qahi Q0O QWT Qf2 Qnl QpL QhR Qak Qav QjX Qap Qcv QbR.

Import QIy Ql9 QcB Qob Qdv Q8u QbsU QcI QdC Qa0 QJ QfZ Qcd Qah QNg QH9 QlG QaL QTY Q06 Qay QiE QgY.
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
Import QT QN QJ QEw Qb3 QaN QaF Qag QfZ Qax Qab QQ Qay Qdv Qai Qcd QbG QZ Qbr Qao Qaa QG.
Import alignment.
Import QaiS Qpz QbC4.
Import SourceSemantics.

Import QU.

Import Qni QU5 QaO.
Import Qbs QGW QS6 Qa0 Qbm QkJ.
Import Qckv.
Import QT QN QJ QEw Qb3 QaN QaF Qag QfZ Qax Qab QQ Qay Qdv Qai Qcd QbG QZ Qbr Qao QG.
Import QaiS Qpz QbC4.
Import QbA Qbb Qah QXv QbCZ QmZ Qaa QaY Qou Qcb.
Import QaMB.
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
Import QbH Quh Qbz2 QaYY QdC Qah Qni Qoo Qb3 Qa0 QG QQ QN QT QJ QaO Qai Qab QfZ Qaa Qag Qa5.
Import alignment.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QeZ Qbl Qag Qbt Qt5 QeR QbC Qbo QbK.
Import Qqw Qf2 Qju QaP Qga.
Import Qcl.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Import Qbgj QaMw QjU QbvZ QarC Qbv.
Import QavN.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda QU Qa9 QaG Qf3.
Import Qwh QbS Qwp QrU Qai QbJ Qsw QfH Qqf.
Import Qw9 QJ9 Qa5 Qay QZI QaL Qbu Qdv Qab Qdz QakP Qch.
Import QacN Qarc QyS Qaj2 QT1 Qbnh QapX QagC QdL Qae QpL Qb6 Qbm QtA.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Import words alignment.
Import QT QN QJ Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ QU QaG Qf3 Qbm.
Import Qwj QapX Qij QcK Qck Qcd.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import alist.
Import option.

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QcN QES Qaa Qah.
Import Qpz QfE QaN9.
Import Qja Qk7 Qbx Qdv Qay Qcd QbG QZ.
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
Import QN QT QU QaB Qat QQ Qag Qce QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import QZI Qga QfH QbZ Qem.
Import QY QHe QeP QafX QaM QjM QiO Qio.
Import alignment.
Import QeZ Qbl Qag Qbt Qt5 QeR QbC Qbo QbK.
Import Qqw Qf2 Qju QaP Qga.
Import Qcl.
Import QJz Qi9.
Import Qa5p Qbp.
Import QKH QJO QaCq QES Qci Qaj QNL.
Import Qv9 QJG.
Import Q4J QK4 Qa4.
Import Qbgj QaMw QjU QbvZ QarC Qbv.
Import QavN.
Import QT QN QJ Qaf Qan QgN Qbb Qoh Qax QbY Qpq Qqm Qhc Qcc Qad QG QZ Qaa QQ Qda QU Qa9 QaG Qf3.
Import Qwh QbS Qwp QrU Qai QbJ Qsw QfH Qqf.
Import Qw9 QJ9 Qa5 Qay QZI QaL Qbu Qdv Qab Qdz QakP Qch.
Import QacN Qarc QyS Qaj2 QT1 Qbnh QapX QagC QdL Qae QpL Qb6 Qbm QtA.
Import QwH QH8 QvP Qbi QiT QhX Qah ProtectedGlobal Qck Qcd QcK Qd8 Qao.
Import words alignment.
Import QT QN QJ Qax QbY Qtg Qqm Qae Qqf Qxj Qv2 Qa1 QsU QdG QeJ QbT Qap Qad QG QZ QgN Qaa QQ QU QaG Qf3 Qbm.
Import Qwj QapX Qij QcK Qck Qcd.
Import QvP Qa5 QeZ QaL Qb6 Qbu Qbl Qag Qbt Qt5 QeR Qan QbC Qbo QbK.
Import QiT Qbi Qao Qd8 QhW.
Import QakP QtA QcN Qda Qab.
Import QES Qo4.
Import QfZ Qbr Qbb QdW QaV Qbv Qah QcS Qa9 Qaf.
Import alist.
Import option.

Import QaA QT Q06 QaBr QaG QQ Qab Qaf QJ Qac Qey QN Qad Qao Qae.
Import Qaj2 QyS Qarc QarC QaMw.
Import QvS QbpI QxM Qhc Qbb QfZ QcN QES Qaa Qah.
Import QfE QaN9.
Import Qja Qk7 Qbx Qdv Qay Qcd QbG QZ.
Import QLz QbC4 Qpz QlE.
Import SourceSemantics.
Import QaYY Qbz2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme ProtectedGlobal Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv QeP Qdg Qao Qkc.
Import Qad QkD Qb3 Qab Qws QaI QU Qaj QY Qcy.

Import Qa6Q Qamr QJC QgQ Qau Qbq QaW QaC Qa0 Qay QbG QE5.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme ProtectedGlobal Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW.
Import Qoh Qsu QsD QiP QaO QgY.
Import Qaf Qbf QbF.
Import Qs8 Qai Qsv QbJ.
Import Qdv QeP Qdg Qao Qkc.
Import Qad QbG QkD Qb3 Qamr Qab Qa0 Qbq Qws QaC QaI QU Qaj QaW QY Qcy QgQ.
Import QE5.
Import Qoo Qaqu QJE Qacf QaG QaP QcD QdC Qbu Qah QfZ Qba QaZ QZ QcI.
Import Qa6Q QbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Import extra.
Import Qan QbY Qax Qb3 Qbsl Qcl Qcy.
Import QaA QE5 Qa0 QkD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy QqH.
Import lemmas.
Import QU5 QGW QS6 Qb3 Qbs QkD Qbm QdV QaO QbA Qws QdQ QkJ.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae Qa0.
Import QbG Qdb Qci.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qbb QbB QaV.
Import words.
Import Qch Qdz Qcd.
Import Qbi QbG Qbr QaV.
Import QfZ Qdv Qai QiO Qio Qamr Qay Qae QQ QcK Qck Qa5 Qax Qan QaY Qab Qbq QaO Qbc QiE QgY Qtf Qfq Qat QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Import QLL QkD Qws Qcp QaC QY Qaj QaM Qah Qba.
Import QB9 Qacf QaP Qaa QaA QcD QZ QaI.
Import Qaqu QcZ Qag Qau QaB Qi9.
Import Qa0e QaHT QaAb QaG Qoo Qdv.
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
Import QG QJ Qax Qbc QQ QmT Qap Qij QbT QcG Qis Qkt Qwl Qqh Qy6 Qa0 Qbq QU QN QT Qat Qae Qau Qab.
Import Qa1 QcW QhR QcJ QbG QgR Qan QbR Qak Qav Qaf Qaa Qag Qbi QaO.
Import Qpz QyO Qdv Qai Qad ProtectedGlobal.
Import QxM Qbv Qcc QcS Qbr Q0x Qao Qju Qcd Qck QcK Qdz.
Import Qbu QcI.
Import QTY QTX QZ QbHx QaB QbiJ QlG Qqp QbP Qba.
Import QaRG QDv QaB1 Q9a QaRH QIy Quh QaHT Qob Qah QfZ QjX QaP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 



 
Definition system_environment_word {F}(start:state 64 F) lower:=forall p u v be,early_system p=true ->
reached QG.entry_call start p u ->FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->
evaluate(p,u)=(None,v) ->lower<=clock v ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w.
End QaOl.

Module QdlG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qag QbH Qcj Qax QdS QeP QcW QhR.
Import QfK QfL Qgl Qbik Qb2I QbWf Qcan QbvQ Qb2K QbpH QaWk QbQF Qcm1 QczR QdX QbXz Qccf Qbc QeL QaM Qan Qfg Qaa Q5Q Qak Qav Qap Qb2J Qej.
Import Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy.
Import QU5 QGW QS6 Qb3 Qbs QkD Qbm QdV QaO QbA Qws QdQ QkJ.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae Qa0.
Import QbG Qdb Qci.
Import QaA Qamr QgQ QJC Qcu QcD Qb6 Qbu QdC QaI QaZ.
Import Qai.
Import QaFz QaOl Q59 QjX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition heads:=match environment_prefix with Seq a (Seq b (Seq c (Seq d (Seq e _))))=>[a;b;c;d;e] |_=>[] end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0) end.
Local Example prefix_shape:environment_prefix=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq write_beneficiary beneficiary_prefix)))).
Proof. vm_compute. reflexivity. Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

 
Theorem environment_heap_word {F}(s t:state 64 F) hp fp sp:mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(before_mark(before_call "execute_block")environment_setup,s)=(None,t) ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\heap_ptr_at t(heap_next hp(n2w 120)) /\w2n hp+120<=w2n(heap_next hp(n2w 120)).
Proof.
intros M P O Run.
change(evaluate(Seq panLang.Skip(Seq env_alloc(Seq clear_environment environment_prefix)),s)=(None,t)) in Run.
destruct(seq_done _ _ _ _ Run) as(i & S & R);rewrite evaluate_eqn in S;injection S as <-.
destruct(seq_done _ _ _ _ R) as(b & Alloc & Rest).
destruct(seq_done _ _ _ _ Rest) as(c & Clear & Writes).
destruct(environment_block_frontier s b hp fp sp M P O Alloc) as(B & Pb & _ & Fit & _).
assert(Mb:=mapped_preserved _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 120)));lia).
pose proof(mapped_preserved _ _ _ _ Clear Mb)as Mc.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I) as(vs & pc & ls & sh & val & mid & Args & Look & Body & _ & ->).
cbn [OPT_MMAP eval] in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity) eq_refl (proj1 Mb) Look (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(lia) Body) as(G & _).
assert(Gc:globals(set_locals(locals b)mid)=globals b)by exact G.
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(rewrite Gc;exact B).
rewrite prefix_shape in Writes.
destruct(environment_store_step _ _ 0 _ _ hp ltac:(lia) Mc Bc Room Writes)as(d1 & W1 & M1 & L1 & G1 & _).
destruct(environment_store_step _ _ 8 _ _ hp ltac:(lia) M1 ltac:(rewrite G1;exact Bc) Room W1)as(d2 & W2 & M2 & L2 & G2 & _).
destruct(environment_store_step _ _ 16 _ _ hp ltac:(lia) M2 ltac:(rewrite G2,G1;exact Bc) Room W2)as(d3 & W3 & M3 & L3 & G3 & _).
destruct(environment_store_step _ _ 24 _ _ hp ltac:(lia) M3 ltac:(rewrite G3,G2,G1;exact Bc) Room W3)as(d4 & W4 & M4 & L4 & G4 & _).
destruct(seq_done _ _ _ _ W4)as(u & Put & Tail).
pose proof(proj2(store_keeps_bindings _ _ _ _ Put))as Gu.
assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord hp))by(rewrite Gu,G4,G3,G2,G1;exact Bc).
destruct(beneficiary_prefix_safe F u t hp(mapped_preserved _ _ _ _ Put M4) Bu Room Tail)as(Gt & _).
assert(All:globals t=globals b)by(rewrite Gt,Gu,G4,G3,G2,G1;exact Gc).
split;[rewrite All;exact B|split;[unfold heap_ptr_at;rewrite All;exact(proj1 Pb)|exact Fit]].
Qed.

 
End QdlG.

Module QGq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qag QbH Qcj Qax QdS QeP QcW QhR.
Import QfK QfL Qgl Qbik Qb2I QbWf Qcan QbvQ Qb2K QbpH QaWk QbQF Qcm1 QczR QdX QbXz Qccf Qbc QeL QaM Qan Qfg Qaa Q5Q Qak Qav Qap Qb2J Qej.
Import Qaj QY Qad QN QT QU QQ Qab QG QJ Qkc Qao Qau QaU Qay Qja QIy.
Import QU5 QGW QS6 Qb3 Qbs QkD Qbm QdV QaO QbA Qws QdQ QkJ.
Import Qni QcI Qbq.
Import Qazt QE5 Qdg QaG QaP QZ QqH Qae Qa0.
Import QbG Qdb Qci.
Import QaA Qamr QgQ QJC Qcu QcD Qb6 Qbu QdC QaI QaZ.
Import Qai.
Import QaFz QaOl Q59 QjX.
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
Import alignment.
Import QT QN Qad Qae QbT QaA QQ.
Import QaCW QaW Qa1.
Import list.
Import QaN2 QJ Qah Qij Qax Qju Qcd Qcv Qm8 QcC QaP QbR Qc2 Qan Qao ProtectedGlobal QbK QaL Qau.
Import extra.
Import Parameters.
Import QhX Qis Qkt QbW Qay QpY Qbc QG Qa1 Qk2 Qao.
Import QcJ Qcc QcN Qbi Qch QcK Qck Qaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ Qap Qdc.
Import QcL QsX QhR QcW QdU QaV QdW Qbm QaA.
Import Qsi QrM Qm1 Qnv Qnl QeA Qbr QkX.
Import QJx Qcc QhX Qhc.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbG QT Qah QaV Qbb QaE Qbr QQ Qaf QJ QeD QaP QbJ QbQt Qbm Qaa QN QG Qt2 Qbv Qch QcA Qad Qao Qau Qae.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei Qam Qe8.
Import QcT Qdt QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qb9 Qln QmP QkQ Qj4.
Import Qrf Qbx QjE Qqv Qjb.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdn Qah Qun QiM.
Import Qpv Qb8 QwL Qg4.
Import Qa3 Qoi QY.
Import QwY QwZ.
Import Qab Qw4 Qbu Qb6 QwF Qeo QaL QbT Qay QbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qej QaSt Qau3 Qf7 Qbr Qbb Qe7 Qaa QJ Qaf Qan Qax QaV QG QeL QaM Qce Qag QT QN QU Qci Qbc Qmd QY Qcp Qdc.
Import Qa0 QaPJ.
Import SourceSemantics.
Import QaVo QdU QcL Qap Qad Qae Qd6 Qfu QfC QbvL Qak QfX.
Import QdlG Qhc Qcb QfE QdH QaE QaPJ Qb6 Qag QdC Qah QcW Qbv Qcc QhX Qbb Qju Qcd QcJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Theorem initialized_tail_state_record input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->
exists bs stop,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at st stop /\w2n bs+80<=w2n stop.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0)by exact(returned_discard_has_clock _ _ _ _ Returned).
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_record_tables _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(base & stop & B & _ & H & _ & Lo & _).
exists base,stop;split;[exact B|split;[exact H|exact(proj1 Lo)]].
Qed.

Example header_observer_checked:
List.forallb(excluded_entry header_bind_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry header_bind_mark Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma before_header_site {F} a b(s u:state 64 F):code s=guest_table ->
header_bind_mark(Seq a b)=false ->excludes_site header_bind_mark before_database_calls a=true ->
reached(Seq a b)s header_binding u ->exists t,evaluate(a,s)=(None,t) /\reached b t header_binding u.
Proof.
intros C Off Clean Path;assert(Mark:header_bind_mark header_binding=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 header_observer_checked) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.

 
Theorem header_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start header_binding u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached header_binding u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry header_binding u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_header_site first_initializer _ entry u (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_header_site sha_start _ a u (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_header_site sponge_start _ b u (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_header_site mpt_ssz_start _ c u (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_header_site mpt_start _ d u (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
assert(Within:keeps_key nibble_key after_mpt_calls header_binding=true)by(vm_compute;reflexivity).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ header_bind_mark (proj2 header_observer_checked) Marks Writes Floor header_binding u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) Within Visit)).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.

Example location_keys_checked:
forallb(Qah.entry_ok sk_key after_init_name)(functions guestAst)=true /\
forallb(Qah.entry_ok(strlit "journal")after_init_name)(functions guestAst)=true /\
forallb(Qah.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\
forallb(Qah.entry_ok nibble_key after_mpt_calls)(functions guestAst)=true /\
forallb(Qah.entry_ok workspace_key post_workspace_function)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

 
Definition environment_located {F}(before:state 64 F)(a:word 64):=
w2n sponge_frontier<=w2n a /\
(forall ws,FLOOKUP(globals before)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall buf,FLOOKUP(globals before)nibble_key=Some(ValWord buf) ->w2n buf+64<=w2n a) /\
(forall key,FLOOKUP(globals before)sk_key=Some(ValWord key) ->w2n key+64<=w2n a) /\
(forall log,FLOOKUP(globals before)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n a) /\
(forall bs,FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n a).

Theorem environment_locations_cut input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall before,reached QG.entry_call start exec_call before ->lower<=clock before ->
exists be hp,FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\heap_ptr_at before hp /\w2n(be+n2w 32)%w+8<=w2n hp /\
digit_workspace_before start(be+n2w 32)%w /\environment_located before(be+n2w 32)%w.
Proof.
intros D start Prior Saved before A Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h2 & bindings & rt & To2 & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h2 D To2)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
destruct(header_input_before_payload input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront & Gap & SiDigit & Keys).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act Ar)as(_ & Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:has_word e(strlit "si")si) end.
{ unfold has_word;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(header_beneficiary_return input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(path_clock_bound _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))
as(-> & st & raw & Rst & Raw & Hst & W & Fl).
destruct(raw_header_source start st (proj1 M) Rst)as(en3 & si3 & pl3 & raw3 & En3 & Si3 & P3 & R3 & Raw3).
unfold has_word in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(payload_header_binding_entry start en3 (proj1 M) En3)as(h3 & ls3 & rt3 & To3 & Act3 & Eq3).
pose proof(unique_header_binding_state start h3 h2 (proj1 M) To3 To2)as ->.
destruct(entry_locals h2 _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To2) Fn Act3 Ar)as(_ & Bd3);subst en3;subst ls3.
unfold has_word in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold gas_cell in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(header_binding_raw input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' & R' & FrontRaw & G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:allocated_through(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(execution_constructor_to_validation_cut start resumed before (hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before (hdr+n2w 40)%w (w2n(hdr+n2w 24)%w) D Root Next Arenas Floor
(ex_intro _ ws (conj Wv WsLow)))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves_cut start env before (hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab & _).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w (N.le_refl _) ltac:(lia) ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia) ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(environment_arenas start env lower M Base Prior Saved E ltac:(pose proof(path_clock_bound _ _ _ _ Rest);lia))as(hp & fp & sp & P & O).
destruct Ae as(ptr & Pp & Lo & _);rewrite(proj1 P)in Pp;injection Pp as <-.
destruct(environment_route _ env before (proj1 Me) Rest)as(t & Path & Tail).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Me) _ _ At) Tail)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Me) Path))as(last & Run & Mg).
destruct(environment_heap_word env last hp fp sp Me P O Run)as(Be & Ht & Grow).
unfold heap_ptr_at in Ht;rewrite(f_equal snd Mg:globals last=globals before)in Be,Ht.
assert(HpLim:w2n hp<=scratchStart)by exact(proj1(proj2 O)).
assert(Off:w2n(hp+n2w 32)%w=w2n hp+32)by(apply frame_slot_offset;change scratchStart with 2952790016 in HpLim;change(dimword 64)with 18446744073709551616;lia).
 
pose proof(path_code _ _ (proj1 M) _ _ To2)as C2.
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) (proj1 M) To2)as(sti & Reach & Route).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cst.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ sti h2 (proj1 header_scan_checked) (proj1(proj2 header_scan_checked)) Cst Route))as(mid & RunB & MgB).
pose proof(read_only_sound _ (@no_reads_sound _) _ (proj2(proj2 header_scan_checked)) _ _ _ Cst RunB)as MgS.
assert(Gh:globals h2=globals sti)by(change(snd(memory_globals h2)=snd(memory_globals sti));rewrite <-MgB,MgS;reflexivity).
destruct(initialized_tail_journal start sti M Base Reach)as(buf & log & stop & (Sk & J & _ & Ps) & Gbl & Glog & _).
destruct(initialized_tail_state_record input ctxt s0 k sti D Reach)as(bs & stop' & Bs & Ps' & Gbs).
unfold heap_ptr_at in Ptr,Ps';rewrite Gh in Ptr;rewrite Ptr in Ps,Ps';injection Ps as <-;injection Ps' as <-.
destruct(header_nibble_workspace start h2 hdr M Base To2 ltac:(unfold heap_ptr_at;rewrite Gh;exact Ptr))as(nib & Gnib & Nk).
pose proof(Nk _ _ (reached_root _ _))as N2.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
 
assert(Carry:forall key allowed val,forallb(Qah.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed payload_header_body=true ->keeps_key key allowed Qfg.constructor_tail=true ->
FLOOKUP(globals h2)key=Some val ->FLOOKUP(globals before)key=Some val).
{ intros key allowed val Cl K1 K2 V.
rewrite(proj2(reached_keeps_key _ _ Cl _ _ _ _ (path_code _ _ (proj1 M) _ _ Resume) K2 To)).
change(FLOOKUP(globals fin)key=Some val).
rewrite(run_keeps_key _ _ Cl (payload_header_body,_) (path_code _ _ (proj1 M) _ _ En) K1 _ _ Whole);exact V. }
assert(SkB:FLOOKUP(globals before)sk_key=Some(ValWord buf))by(apply(Carry _ _ _ CSk);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Sk]).
assert(JB:FLOOKUP(globals before)(strlit "journal")=Some(ValWord log))by(apply(Carry _ _ _ CJ);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact J]).
assert(BsB:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(apply(Carry _ _ _ CBs);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Bs]).
assert(NB:FLOOKUP(globals before)nibble_key=Some(ValWord nib))by(apply(Carry _ _ _ CNib);[vm_compute;reflexivity|vm_compute;reflexivity|exact N2]).
assert(WB:FLOOKUP(globals before)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ CWs _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function validation_site=true) Next));exact Wv. }
 
clear - Be Ht Off Grow SiDigit SiFront Gap Low Room WsLow Slot Top Lo Gnib Gbl Glog Gbs WB NB SkB JB BsB.
exists hp,(heap_next hp(n2w 120));split;[exact Be|split;[exact Ht|split;[rewrite Off;lia|split]]].
{ intros w Hw;pose proof(SiDigit w Hw);rewrite Off;lia. }
unfold environment_located;rewrite !Off;split;[lia|split;[intros w Hw;rewrite WB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite NB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite SkB in Hw;injection Hw as <-;lia|split;[intros w Hw;rewrite JB in Hw;injection Hw as <-;lia|intros w Hw;rewrite BsB in Hw;injection Hw as <-;lia]]]]].
Qed.
End QGq.

Module QasY.
Import QaO Qab Q9a QGq QbX.
Import Qak Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qbn Qas Qai QbG QeO QaR QU Qaa Qac QN QT Qaf QJ QQ QG.
Import Qah Qaz Qcb Qbb Qbv Qb0 QaA QPE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma beacon_env_band args sys input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->lower<=clock b ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
system_call_entry args b sys ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
w2n(block_key_address bs)+64<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
destruct(block_entry_word start b lower M (declaration_base _ _ _ D) U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tbb.
destruct(environment_locations_cut input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env & hpE & Be & Hp & Room & _ & Loc).
rewrite BeB,Be in Name;injection Name as <-.
intros (vs & fn & ls & rt & _ & _ & Es) Root.
destruct(initialized_system_key_address input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0 & Bs0 & Sk).
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG & _) & _).
rewrite BsG in Bs0;injection Bs0 as <-.
destruct location_keys_checked as(CSk & _).
rewrite(proj2(reached_keeps_key _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key after_init_name exec_call=true)ToB))in Sk.
exact(proj1(proj2(proj2(proj2 Loc)))_ Sk).
Qed.
End QasY.

Module QbMI.
Import Qaz.
Import QkC.
Import Qam.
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
Import QaAh QFl Qa24 QY QT Qah QMy QMB QBz Qazy Qaya Qvv QAu Qre QpJ QaT QZ Qaq Qasv Qtm QaE Q8l QQ QbO Qab Qai Qer Qct Qaf QcB QJ Qag Qaa Q09 QN QG QaJ Qgo QayB.
Import QaO3 Qbp6.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Definition tstore_saved_words (start s t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log builder fence first:Prop:=
exists kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) /\
w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n log /\
(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory s a).

Theorem tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
(forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first /\(forall a,contained_word tx 72 a \/contained_word fence (w2n first-w2n fence) a ->memory t a=memory s a) /\startup_stack t ev rec.
Proof.
intros D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run.
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcB.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s y /\forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory y a=memory s a).
assert(KeepTx:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords (Pair & Old);split.
- refine(beacon_pair_then s x y bs pl rows n bo arr tx log builder msg fence first Pair _).
destruct Frame as[Eq|(Mx & Dm & Byte & Keys & Idx)].
+ exact(beacon_pair_frame x y bs pl rows n bo arr tx log builder msg fence first Eq).
+ exact(beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After Dm Byte Keys Idx LowWords).
- intros i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Offset as(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell.
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & (Pt & Same) & StackT).
split;[exact Rt|split;[exact Pt|]].
split;[exists kb;exact(conj Init(conj (proj1 Order)(conj KeyGap Same)))|split;[|exact StackT]].
intros a W;apply Same;exact(tstore_record_word bs pl rows n bo arr tx log builder fence first kb a ltac:(lia) Before KeyGap After TF W). }
refine(placed_rows_dispatch Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Lo ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Fields & St).
split;[exact Ry|split;[|exact St]].
split;[exact(beacon_pair_then s h y bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame s h bs pl rows n bo arr tx log builder msg fence first Eq) Py)|].
intros i Offset;rewrite Fields by exact Offset;now rewrite(f_equal (@memory 64 _) Eq:memory h=memory s).
Qed.

Theorem tstore_dispatch_live input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->driver_stack_placed s ->transaction_fields_after_record s tx ->message_warm_order s msg ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t /\tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first /\driver_stack_placed t /\transaction_fields_after_record t tx /\message_warm_order t msg.
Proof.
intros D start main M Base Sys Path Time U P After (ev & rec & Fr & Lim & Gap & Stack) Fields Warm
(prior & (rn & L & Facts) & Bound) Fetch Run.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot.
pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
destruct(tstore_dispatch_rows input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo L
D M Base Sys Path Time U P After Fr Gap Lim Stack Floor
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)) Fetch Run)
as((next & (c & Post) & End) & Pair & Saved & Same & Final).
split.
2:{ split;[exact Pair|split;[exact Saved|]].
split;[exists ev,rec;exact(conj Fr(conj Lim(conj Gap Final)))|].
pose proof Post as(_ & _ & _ & _ & (hp & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _) & _).
pose proof(w2n_lt hp).
split.
- apply(transaction_field_floor_frame s t tx Fields);intros spec In;apply Same;left.
pose proof(tx_row_offset_fit spec In);unfold contained_word;rewrite frame_slot_offset by lia;lia.
- refine(message_warm_order_frame s t msg ltac:(lia) _ Warm).
intros a In;apply Same;right;unfold contained_word in *;lia. }
exists next;split;[exists c,L;exact Post|exact End].
Qed.
End QbMI.

Module QczU.
Import Ast.
Import SourceSemantics.
Import QaY1 QaGx QG QJ QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Q5i QbMI Qa24 Qzm QawZ Qfe QaE Qaz QZ.
Open Scope N_scope.

Theorem tstore_driver_inputs input ctxt s0 k p (sys:state 64 HostMemory.HostMemory) head s t bs pl rows n bo arr tx log builder fence first cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p head ->
installed_key_before start pl ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
(forall a,driver_input_word head bs pl bo a ->memory s a=memory head a) ->
tstore_saved_words start s t bs pl rows n bo arr tx log builder fence first ->
forall a,driver_input_word head bs pl bo a ->memory t a=memory head a.
Proof.
intros D start Sys At Low ((_ & _ & PL & _) & (idx & hp & key & j & hdr & tab & _ & _ & J & _ & _ & _ & End & BA & _) & _)
Journal Earlier (kb & Init & Bs & Key & Saved).
rewrite Journal in J;injection J as <-.
specialize(Low kb Init).
pose proof(w2n_lt arr).
intros a E;rewrite <-(Earlier a E);apply Saved.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx a ltac:(lia) ltac:(lia) E)as(b & len & R & W).
assert(Away:w2n kb+32<=w2n a /\(w2n a+8<=w2n bs \/w2n bo<=w2n a)).
{ destruct E as[E|(_ & Below & _ & Work & _)].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- pose proof(proj2(proj1(system_workspace_order input ctxt s0 k sys p head a D Sys At)Work)kb Init);lia. }
split;[right;lia|split;[lia|split;[lia|]]].
exists b,len;split;[left;left;exact R|exact W].
Qed.
End QczU.

Module Qa4m.
Import panLang.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QbzX QjH QU Q4g QcX Qpj Qur QeN Qfm Qbf QbF QbA QQ QdF Qab QaB QJ Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.

 
Definition child_cleanup {F}(x y:state 64 F):Prop:=
exists mid fin ep en z,
reached frame_iteration x frame_finish_select mid /\state_frame mid=state_frame x /\
has_word mid(strlit "done")(n2w 1) /\evaluate(frame_finish_select,mid)=(None,fin) /\
~has_word fin(strlit "go")(n2w 0) /\y=leave_local x fin(strlit "done") /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep kind_test=Some(ValWord(n2w 0)) /\
reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin) /\
state_frame en=state_frame ep /\reached child_arm ep QcX.finish_body en /\
((exists rv,evaluate(QcX.finish_body,en)=(Some(panSem.Return rv),z) /\state_frame fin=state_frame z) \/
(exists exn,evaluate(QcX.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame fin=state_frame u)).

Theorem continuing_cleanup {F}(x y:state 64 F) j:
mapped x ->evaluate(frame_iteration,x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step x y j ->
child_cleanup x y.
Proof.
intros M Run Next (mid & fin & work & Sel & Done & Same & End & _).
assert(At:reached frame_iteration x frame_finish_select mid).
{ change frame_iteration with (Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select)).
eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Sel)]. }
assert(Eq:y=leave_local x fin(strlit "done")).
{ change(evaluate(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select),x)=(None,y))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite (evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(frame_step_select,?st)]=>change(evaluate(frame_step_select,st)=(None,mid))in Sel end.
rewrite Sel,End in Run;rewrite (proj2 (bool_decide_spec _) eq_refl)in Run;now injection Run. }
assert(Go:~has_word fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Eq in Next;destruct(frame_loop_enter _ Next)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity. }
destruct(finish_branches_root mid fin Done End)as(ep & _ & Epi & [(Stop & _)|(Test & Arm & Eval)]);[contradiction|].
destruct(beacon_child_exit ep fin (path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Arm) Eval)as(en & z & Frame & Visit & Exit).
exists mid,fin,ep,en,z;do 12 (split;[assumption|]);exact Exit.
Qed.
End Qa4m.

Module QaLi.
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
Import Parameters.
Import QY QT Qah QU QMg Qee QfD Qcm QaT QZ QbM Qaq QaK Qa4 QQ QbO QaN Qct QJ Qac QmC QN QEg QanQ QaF Qjt.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


 
Lemma simple2_word_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec watch:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
handler_outside ev rec watch ->
let Q:=fun y:state 64 F=>memory y watch=memory a watch /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
memory y watch=memory a watch) ->
evaluate(frame_dispatch_call,a)=(None,out) ->active_child out ev /\memory out watch=memory a watch.
Proof.
intros Live Site Fetch M Fe Gap Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[now rewrite(f_equal (@memory 64 _) SF:memory y=memory x)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(conj Ez Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ez|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Words watch Hand);exact Qz.
Qed.

Definition destruct_watch (ev x:word 64):=x=(ev+n2w 112)%w \/w2n ev+280<=w2n x.

Lemma destruct_word_dispatch {F} main(start s t:state 64 F)ev rec:
startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body guestFn_op_selfdestruct)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfdestruct,h)=(r,y) ->finish_or_error r ->
forall x,destruct_watch ev x ->memory y x=memory s x) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Body Run.
assert(Watch:forall x,destruct_watch ev x ->active_child t ev /\memory t x=memory s x).
2:{ destruct(Watch _ (or_introl eq_refl))as(A & W);exact(conj A(conj W(fun x H=>proj2(Watch x (or_intror H))))). }
intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold destruct_watch in Where;destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
exact(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec x St Site Fetch M Fr Gap Hd
(fun h y r Hit Eq Eval Good=>Body h y r Hit Eq Eval Good x Where) Run).
Qed.
End QaLi.

Module QaXL.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Q9L QbMH Qcm0 QY QaK Qq1 Qb1 QdF QbF Qbf QaR QbA.
Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition located_target (s:S) msg bs:Prop:=
forall ev,active_child s ev ->target_location s ev msg bs.

Lemma located_seed (head:S) msg bs dst:
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
located_target head msg bs.
Proof.
intros Slot To End.
intros ev A;refine(root_target_location head head ev msg bs dst To End _ A).
intros [(child & Act & Bad)|Bad];[exact(Bad(Slot child Act))|exact(Bad eq_refl)].
Qed.

 
Definition target_loss (head:S) msg bs (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y ev,Qb1.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\active_child y ev /\~target_location y ev msg bs /\
Filter (dec_clock x) y /\
(~active_child x ev \/gas_cell y ev 112<>gas_cell x ev 112 \/
exists pm,gas_cell x ev 112=panSem.Word pm /\gas_cell y pm 32<>gas_cell x pm 32).
End QaXL.

Module QcSH.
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

Import QFM QaLi QbkU QaXL Qby QY QjH Qah Qee QfD Qff QZ QbM QaK QQ Qer Qct Qac Qag Qlp QN QeH Qjt Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma catch_record_keep (s t:S) tx msg hp bs:
heap_ptr_at t hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
call_records s t tx msg /\ (located_target s msg bs ->located_target t msg bs).
Proof.
intros Hp Cap Msg Tx Ms Stack Run.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(H:heap_ptr_at s hp).
{ unfold heap_ptr_at in Hp;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Keys in Hp;[exact Hp|unfold catalog_opcode_keys,table_global_keys;cbn;tauto]. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Keep:call_records s (set_locals(locals s)u) tx msg).
{ refine(records_from_words s _ tx msg hp hp H Hp (N.le_refl _) D Byte _).
intros p Cell;apply Words;pose proof(record_word_bound s tx msg hp H Msg Tx p Cell);lia. }
split;[exact Keep|].
intros Loc e Active;unfold active_child in Active;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord e))in Active.
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Ev in Active;injection Active as <-.
destruct(Loc ev A)as(pm & addr & Slot & Field & Key & Place).
exists pm,addr.
destruct(exception_frame_keys en u ev rec err rv [] eq_refl Ms E A C Fr Gap eq_refl Body)as(_ & High).
assert(W:forall x,destruct_watch ev x ->memory u x=memory s x).
{ intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold destruct_watch in Where;destruct Where as[->|Above];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro Eq;apply(f_equal w2n)in Eq;lia]).
exact(High x Hd). }
split;[unfold gas_cell;cbn[set_locals memory];rewrite W by(now left);exact Slot|].
split;[|exact(conj Key Place)].
destruct Place as[->|Top];[rewrite(proj1 Keep);exact Field|].
unfold gas_cell;cbn[set_locals memory];rewrite W by(now right);exact Field.
Qed.

Lemma record_suffix (z t:S) tx msg bs:
mapped z ->driver_stack_placed t ->
(exists hp,heap_ptr_at t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
call_records z t tx msg /\ (located_target z msg bs ->located_target t msg bs).
Proof.
intros M Stack (hp & Hp & Cap & Msg & Tx) Cases.
assert(F:forall a b:S,state_frame b=state_frame a ->located_target a msg bs ->located_target b msg bs).
{ intros a b Eq;change(located_target(state_frame a)msg bs ->located_target(state_frame b)msg bs);now rewrite Eq. }
destruct Cases as[Eq|(h & u & H & Catch & U)].
- exact(conj(call_records_frame z t tx msg Eq)(F z t Eq)).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at in *;now rewrite <-(f_equal globals U:globals t=globals u)).
assert(St:driver_stack_placed u).
{ destruct Stack as(ev & rec & Fr & Lo & Gap & St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(startup_stack_data t u ev rec);[|exact St].
change(memory_globals(state_frame u)=memory_globals(state_frame t));now rewrite U. }
destruct(catch_record_keep h u tx msg hp bs Hu Cap Msg Tx Mh St Catch)as(K & L).
split.
+ exact(call_records_trans z h t tx msg(call_records_frame z h tx msg H)
(call_records_trans h u t tx msg K(call_records_frame u t tx msg U))).
+ intro Loc;exact(F u t U(L(F z h H Loc))).
Qed.
End QcSH.

Module QaSF.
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
Import QbkU QGm QZ Qaq Qih Qt6 QbL Qhf QaQ Qam QaJ Qad Qbe QaS.
Open Scope N_scope.

Definition emit_layout {F}(s:state 64 F) ev tx msg:=
owned_merge_log s ev (fun p=>record_word s tx msg p \/p=(ev+n2w 88)%w).

Lemma reserved_record_word {F}(s:state 64 F)bs tx msg fence first owns data size:
runtime_tables_owning s bs tx msg fence first owns ->owns data size ->w2n msg+176<=w2n data ->
forall p,record_word s tx msg p ->w2n p+8<=w2n data \/w2n data+size<=w2n p.
Proof.
intros R O Above p Word.
destruct(reserved_lookup_apart s bs tx msg fence first owns data size R O Above)
as(hp & old & fresh & warm & Ptr & _ & Tx & _ & Ready & Apart).
destruct R as(h & _ & _ & _ & _ & _ & _ & _ & TF & FM & MF & FH & _).
apply Apart.
destruct Word as[->|(spec & Kind & [->|(top & r & base & len & _ & Slot & Tr & Seg & Cell)])].
- right;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s top hp r q (proj1 Tr) (Ready q I) Same)as Id;subst q.
right;right;right;exists r,base,len;auto.
Qed.

Lemma reserved_emit_layout {F}(s:state 64 F)ev rec bs tx msg fence first hp:
frame_record ev ->full_packet s ev rec ->reserved_log s bs tx msg fence first ev ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
emit_layout s ev tx msg.
Proof.
intros (Pf & Roof & _) (tab & keys & nodes & ord & max & size & stride & _ & _ & _ &
(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Fit & End & _) & _) Res H Hi Msg Tx.
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,List.In i [0;8;16] ->w2n(l+n2w i)%w=w2n l+i).
{ intros i In;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia. }
intros p [Watch| ->].
- pose proof(record_word_bound s tx msg hp H Msg Tx p Watch)as Bound.
intros[(i & In & ->)|Span];[rewrite Off in Bound by exact In;lia|].
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Res l data cap Slot (proj1 Vec)(proj2(proj2 Vec))Small ltac:(lia))as(Above & owns & Rt & O).
destruct(reserved_record_word s bs tx msg fence first owns data _ Rt O Above p Watch);lia.
- assert(Top:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros[(i & In & E)|Span];[apply(f_equal w2n)in E;rewrite Off in E by exact In;cbn in In;intuition lia|lia].
Qed.
End QaSF.

Module Qa8k.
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
Import QaSF QbkU QLQ QY QnR Qfq QbL QaJ Qad Qxt Qd4 Qb2.
Open Scope N_scope.

 
Lemma record_word_back {F}(s t:state 64 F)tx msg hp:
remaining_links s tx ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->
forall p,record_word t tx msg p ->record_word s tx msg p.
Proof.
intros (St & Cr) H Dom Byte Keep p [A|(spec & Kind & [Slot|(h & r & base & len & _ & Field & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- assert(Link:linked_transaction_field s tx spec)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0 & q & H0 & Old & Live).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
assert(Same:gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ apply Keep;right;exists spec;auto. }
rewrite Same,Old in Field;injection Field as Addr.
assert(New:truncate_row t hp q).
{ apply(truncate_row_segments s t hp q Live Dom Byte).
intros b n a Sg C;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,q,b,n;auto 6. }
pose proof(reusable_address_unique t hp h q r (proj1 New)(proj1 Tr)Addr)as Id;subst r.
right;exists spec;split;[exact Kind|right];exists hp,q,base,len;auto 6.
Qed.

Definition log_header_frame {F}(s t:state 64 F) ev:Prop:=
gas_cell t ev 88=gas_cell s ev 88 /\
forall l,gas_cell s ev 88=Word l ->forall i,List.In i [0;8;16] ->gas_cell t l i=gas_cell s l i.




Import Qih QZ Qaq.

 
Definition record_coverage {F}(s t:state 64 F) tx msg (hp:word 64):Prop:=
forall p,record_word t tx msg p ->
record_word s tx msg p \/ w2n hp<=w2n p<scratchStart.

Lemma emit_layout_coverage {F}(s t:state 64 F)ev tx msg hp rec:
frame_record ev ->full_packet s ev rec ->heap_ptr_at s hp ->
emit_layout s ev tx msg ->log_header_frame s t ev ->
record_coverage s t tx msg hp ->emit_layout t ev tx msg.
Proof.
intros (_ & Roof & _) (tab & keys & nodes & ord & max & size & stride & _ & _ & _ & _ & _ & _ & Safe) Ptr
(l & data & n & cap & Slot & (Data & Len & Size) & Low & Gap & Pos & Fit & End & Clear) (Pub & Header) Back.
exists l,data,n,cap;rewrite Pub;split;[exact Slot|split].
- unfold vector_words;rewrite !Header by(first[exact Slot|cbn;auto]);auto.
- refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p [W|R];[|apply Clear;auto].
destruct(Back p W)as[Old|Fresh];[apply Clear;auto|].
change scratchEnd with 2965299200 in Roof.
intros[(i & In & ->)|Span].
+ rewrite frame_slot_offset in Fresh.
* lia.
* change(dimword 64)with 18446744073709551616;cbn in In;intuition lia.
+ assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(proj2(Safe l data cap Slot Data Size Small) ltac:(lia) (cap-1) ltac:(lia))
as((h & H & Bound) & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as Eq;subst h;lia.
Qed.
End Qa8k.

Module QdlH.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY Qh6 QT QU QZ QaD QQ Qg0 QkB Qbh QaH QCh Qarg QN Qam Qar QaJ Qpt Qad QaX Qxt QaS Qd4 Qb2 Qae.

Open Scope N_scope.

Import Qa8k QbkU QLQ QnR QlT QbL QbXg.
Import Parameters.
Local Opaque evaluate guest_table.

Lemma coverage_trans {F}(s t u:state 64 F)tx msg hp top:
record_coverage s t tx msg hp ->record_coverage t u tx msg top ->
w2n hp<=w2n top ->record_coverage s u tx msg hp.
Proof.
intros A B Le p W;destruct(B p W)as[Mid|Fresh];[exact(A p Mid)|right;lia].
Qed.

Lemma transaction_set_coverage {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
remaining_links s tx ->record_coverage s t tx msg hp.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run (St & Cr).
destruct(returning_transaction_set_keeps_linked_fields s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)
as((stop & old & fresh & warm & Stop & _ & Hi & _) & Cells & _).
intros p [A|(peer & Kind & [Addr|(h & q & b & len & H & Field & Tr & Seg & Cell)])].
- left;now left.
- left;right;exists peer;auto.
- assert(Fit:record_offset peer+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Cells in Field by exact Fit.
destruct(classic(peer=spec))as[->|Ne].
+ rewrite Slot in Field;injection Field as Eq.
destruct(public_set_supported_key s t hp r key (Word value) ret Linked Ptr Align Limit Key Map T K V Run)
as[Same|(ns & ord & top & Pt & _ & New)].
* pose proof(reusable_address_unique t hp h r q (proj1 Same)(proj1 Tr)Eq)as Id;subst q.
left;right;exists spec;split;[exact Kind|right];exists hp,r,b,len;auto 6.
* pose proof(reusable_address_unique t top h _ q (proj1 New)(proj1 Tr)Eq)as Id;subst q.
pose proof(heap_fold t stop top Stop Pt)as Id;subst top.
pose proof New as((Base & _ & Str & Rep) & _).
destruct(reusable_table_contents_segments t stop _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & ((Hdr & NR & OR) & KL & KN & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
{ left;right;exists spec;split;[exact Kind|right];exists hp,r,(table_address r),88.
refine(conj Ptr(conj Slot(conj Linked(conj (or_introl(conj eq_refl eq_refl)) Cell)))). }
all: right;unfold contained_word in Cell;change(w2n heap_limit)with scratchStart in Hi;
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR,Cell,End;lia.
+ assert(Link:linked_transaction_field s tx peer)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0 & other & Heap & Other & Row).
pose proof(heap_fold s hp h0 Ptr Heap)as Id;subst h0.
rewrite Other in Field;injection Field as Eq.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer (not_eq_sym Ne) Slot (proj1 Linked) Other (proj1 Row))as Apart.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(New:truncate_row t hp other).
{ apply(truncate_row_segments s t hp other Row Domain Byte).
intros c n0 a Sg C.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c n0 Sg)as(Low & Len & Top).
exact(reusable_set_segment s t hp r key value ret (proj1 Linked)Ptr Limit Map T K V Run
c n0 a Low Len Top((proj1(apart_as_segments _ _))Apart c n0 Sg)C). }
pose proof(reusable_address_unique t hp h other q (proj1 New)(proj1 Tr)Eq)as Id;subst q.
left;right;exists peer;split;[exact Kind|right];exists hp,other,b,len;auto 6.
Qed.
End QdlH.

Module QaY8.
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
Import QFM QbkU QY QaH0 QnR QZ Qac QbL Qbh QaH Qam Qar QaJ Qad Qbe QaS Qd4 Qb2.
Open Scope N_scope.

Definition record_frame {F}(s t:state 64 F)tx msg:Prop:=
forall p,record_word s tx msg p ->memory t p=memory s p /\record_word t tx msg p.

Lemma record_frame_trans {F}(s u t:state 64 F)tx msg:
record_frame s u tx msg ->record_frame u t tx msg ->record_frame s t tx msg.
Proof.
intros A B p W;destruct(A p W)as(E & V);destruct(B p V)as(Ft & Post);exact(conj(eq_trans Ft E)Post).
Qed.

Lemma record_frame_data {F}(s t:state 64 F)tx msg:
state_frame t=state_frame s ->record_frame s t tx msg.
Proof.
intros E p W;pose proof(f_equal (@memory 64 _)E:memory t=memory s)as Mem.
split;[now rewrite Mem|].
destruct W as[A|(spec & Kind & [Slot|(hp & r & base & len & H & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists hp,r,base,len.
refine(conj _ (conj _ (conj (truncate_row_data s t hp r Mem (f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)Tr)(conj Seg Cell)))).
+ change(heap_ptr_at(state_frame t)hp);rewrite E;exact H.
+ unfold gas_cell;rewrite Mem;exact Slot.
Qed.

Lemma record_frame_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->
gas_cell t msg 32=gas_cell s msg 32 ->
(forall spec,call_mark spec ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,heap_ptr_at s hp ->
gas_cell s tx(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
record_frame s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Dom Byte Field Slots Keep.
intros p [->|(spec & Kind & [->|(h & r & b & len & H & Slot & Tr & Seg & Cell)])].
- split;[exact Field|now left].
- split;[exact(Slots spec Kind)|right;exists spec;auto].
- split;[exact(Keep spec Kind h r H Slot Tr b len p Seg Cell)|].
right;exists spec;split;[exact Kind|right].
pose proof(truncate_row_segments s t h r Tr Dom Byte (Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite (Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(reusable_address_unique t h top r q (proj1 Post) Ready Same)as Id;subst q.
exists top,r,b,len;rewrite Slots by assumption.
exact(conj Ptr(conj Slot(conj(conj Ready(proj2 Post))(conj Seg Cell)))).
Qed.

Lemma record_frame_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
record_frame s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _) R Ptr Dom Byte Keep.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 G q I)) Same)as Id;subst q.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.
End QaY8.

Module QatA.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qa8k QdlH QaY8 QLQ QY QT QU QnR QQ Qg0 Qag QaH QCh QN Qar QaJ Qpt Qad QaX QaS Qb2 Qae.
Open Scope N_scope.

Import Parameters.
Local Opaque evaluate guest_table.


Import finite_map.

Definition covered_step {F}(s t:state 64 F)tx msg:Prop:=
forall hp,heap_ptr_at s hp ->exists stop,heap_ptr_at t stop /\
w2n hp<=w2n stop /\record_coverage s t tx msg hp.

Lemma covered_trans {F}(s t u:state 64 F)tx msg:
covered_step s t tx msg ->covered_step t u tx msg ->covered_step s u tx msg.
Proof.
intros A B hp H;destruct(A hp H)as(top & Pt & Le & X).
destruct(B top Pt)as(stop & Ps & Le2 & Y).
exists stop;exact(conj Ps(conj (N.le_trans _ _ _ Le Le2)(coverage_trans s t u tx msg hp top X Y Le))).
Qed.

Lemma covered_data {F}(s t:state 64 F)tx msg:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->covered_step s t tx msg.
Proof.
intros Data Dom Byte hp H.
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(M:memory t=memory s)by exact(f_equal fst Data).
exists hp;split;[unfold heap_ptr_at;now rewrite G|split;[lia|]].
intros p W;left.
destruct W as[A|(spec & Kind & [Slot|(h & r & base & len & Ph & Slot & Tr & Seg & Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists h,r,base,len.
refine(conj _ (conj _ (conj (truncate_row_data t s h r (eq_sym M)(eq_sym Dom)(eq_sym Byte)Tr)(conj Seg Cell)))).
+ unfold heap_ptr_at in Ph;now rewrite G in Ph.
+ unfold gas_cell in Slot;now rewrite M in Slot.
Qed.

Lemma covered_frame {F}(s t:state 64 F)tx msg hp stop:
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->remaining_links s tx ->
record_frame s t tx msg ->covered_step s t tx msg.
Proof.
intros H P Le Dom Byte L Fr h Ph.
pose proof(heap_fold s hp h H Ph)as Eq;subst h.
exists stop;refine(conj P(conj Le _)).
intros p W;left;exact(record_word_back s t tx msg hp L H Dom Byte (fun a U=>proj1(Fr a U)) p W).
Qed.

Lemma covered_set {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))
key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
remaining_links s tx ->covered_step s t tx msg.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links h Ph.
pose proof(heap_fold s hp h Ptr Ph)as Eq;subst h.
destruct(runtime_set_with_key s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit (or_introl Key) Map T K V Run)
as(stop & target & Stop & Span & _).
exists stop;exact(conj Stop(conj (proj1 Span)
(transaction_set_coverage s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret
Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links))).
Qed.
End QatA.

Module Qcm3.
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
Import Qdu Qaw QaY8 Qa3 QY QT QU Qj3 QyD QZ QaD Qdh QQ Qac QbL QkB QarL Qbh QaH QN Qam Qar QaoJ QaJ Qad Qbe QaS.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma record_frame_set {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows /\(record_offset spec<>24 /\record_offset spec<>56) /\
List.In item fresh /\leaf_table_slot s tx(record_offset spec)(table_address item)) ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address item) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
record_frame s t tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec & _ & _ & I & _)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_segment en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)(proj2(proj1 Group item In)) b len Ob) Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Exit,<-Entry;exact D.
- change(be(state_frame t)=be(state_frame s));rewrite Exit,<-Entry;exact B.
- unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ destruct Where as[Old|[W|(sp & Sp & Off & It & Sl)]].
- rewrite map_app in ND;exact(nodup_app_distinct old fresh item q (proj1(nodup_app_inv _ _ ND)) Old Iq).
- intro E;apply(nodup_app_distinct (old++fresh) warm q item ND (in_or_app _ _ _ (or_intror Iq)) W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member _ Sl (proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Lemma record_frame_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset spec)name,s)=(None,t) ->
record_frame s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(record_frame_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj _ (conj _ Slot)));[lia|]. rewrite Eq;apply in_elt.
Qed.

Lemma record_frame_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
record_frame s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(record_frame_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End Qcm3.

Module QbkV.
Import Base.
Import words.
Import panSem.
Import Qaw QY Qh6 QZ QaD QbL Qbh QaH QMq Qam Qar QaJ Qad Qxt QaS Qd4 Qb2.

Import QaY8 Qcm3 QFM QbkU QnR QQ QU QT Qbe Qac QN.
Import extra.
Import string.
Import mlstring.
Import Ast.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Lemma record_frame_owned {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp base bytes:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->message_table_regions bs pl rows n bo arr tx log builder fence first base bytes ->
w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->
memory t a=memory s a) ->record_frame s t tx msg.
Proof.
intros Tables Post Ptr Owned Before Domain Byte Keep.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & TxFence & Fence & Msg & First & _).
pose proof(heap_fold s hp cap Ptr Heap)as Eq;subst cap.
refine(record_frame_rows s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- unfold gas_cell;apply Keep;[|right];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;[|right];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind cap row H Slot Linked b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(heap_fold s hp cap Ptr H)as Eq;subst cap.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec (table_address row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Actual (proj1 Linked) Address)).
subst actual.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Low Wide b len Seg)as(_ & _ & Top).
specialize(Apart base bytes b len Owned Seg).
unfold segment_apart in Apart;unfold contained_word in Cell;apply Keep;lia.
Qed.

Lemma record_frame_peer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->record_offset spec<>24 ->record_offset spec<>56 ->
gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
record_frame s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member A B Cell M T K V Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
pose proof(proj2 Slot)as Read;rewrite Cell in Read;injection Read as ->.
refine(record_frame_set s t s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret
Lay Post _ M eq_refl eq_refl T K V Run).
right;right;exists spec;refine(conj Member(conj (conj A B)(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
End QbkV.

Module QE8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdu Qaw Qfy Qbl QaA QlA QT QQQ QU Qba Qavw QcS Qbg QFS QaE Qsl QQ Qcz Qat Qxu QJI Qab Qbp Qag QTH QPQ QaH QaQ QN Qaz QaJ Qad Qao QaS Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Lemma owning_data_same {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->memory_globals t=memory_globals s ->
memaddrs t=memaddrs s ->be t=be s ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros R Data D B.
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(owning_heap_frame s t bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold heap_ptr_at;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.

Theorem get_code_regions {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run owns Rt.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(owning_data_same s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(owning_data_same s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(owning_storage_key_frame entry z bs tx msg fence first O
(owning_state_frame en entry _ _ _ _ _ _ eq_refl Pre) BufR Lo Floor Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(owning_linked_transaction_read_mark u mid bs pl rows n bo arr tx log builder msg fence first O
(Build_record_table 40 52 56 8) "k" buf item h (owning_state_frame z u _ _ _ _ _ _ eq_refl Ck)
BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia) Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(owning_data_same mid t _ _ _ _ _ _ Imid All D B).
Qed.
End QE8.

Module QxP.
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
Import QE8 QnR Qxu Qac Qag QaQ Qam Qbk.
Open Scope N_scope.

 
Definition relocation_step {F}(x y:state 64 F)bs tx msg fence first :=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning y bs tx msg fence first owns /\
forall b len,owns b len ->w2n msg+176<=w2n b ->
forall p,contained_word b len p ->memory y p=memory x p.

Lemma relocation_data {F}(x y:state 64 F)bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
relocation_step x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(owning_data_same x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma relocation_frame {F}(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->relocation_step x y bs tx msg fence first.
Proof.
intro E;exact(relocation_data x y bs tx msg fence first (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)).
Qed.

Lemma relocation_trans {F}(s x y:state 64 F)bs tx msg fence first:
relocation_step s x bs tx msg fence first ->relocation_step x y bs tx msg fence first ->
relocation_step s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Lemma relocation_heap {F}(s t:state 64 F)bs tx msg fence first hp stop:
table_heap_frame s t hp stop ->relocation_step s t bs tx msg fence first.
Proof.
intros Frame owns R;split;[exact(owning_heap_frame s t bs tx msg fence first owns hp stop R Frame)|].
intros b len I L p W.
destruct Frame as[Ptr _ _ _ _ _ _ _ Keep].
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
destruct(Bound b len I)as(_ & _ & End);unfold contained_word in W;apply Keep;lia.
Qed.
End QxP.

Module QaO7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qaw Qfy Qbl QatA QbkV QLQ QY QT Qbwx QaKE Qani QU Qax QcS QbcQ QQ Qa6 QcO QeT Qab QeM QNU Qaf Qan QaqN QJ QbeQ QhL Qag QbL QaH QMq QN Qam Qar Qaz Qbv QaJ Qpt Qad QaX Qgo Qao Qxt QaS Qwx Qb2.
Import QxP Qc1 Qhq Qavw QJI Qg0.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](QcO.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->remaining_links s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\relocation_step en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\relocation_step en s bs tx msg fence first).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cov & Rel);split.
- exact(covered_trans en s t tx msg Cov (covered_data s t tx msg Data Dom Byte)).
- exact(relocation_trans en s t bs tx msg fence first Rel (relocation_data s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(covered_data en en tx msg eq_refl eq_refl eq_refl)(relocation_frame en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(relocation_trans en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key (n2w 1) ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query (path_mapped _ _ _ _ Map Entered) T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0 (or_intror I) W). }
exact(covered_set z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key (n2w 1) ret
Tables MemberMark Field Selected Ptr Align Hi Query (path_mapped _ _ _ _ Map Entered) T K V Run (marked_links z tx Links)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(relocation_trans en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
pose proof(owning_storage_key_frame z t bs tx msg fence first O Group (or_introl Buffer)
(proj1 Order)(proj2 Order) Names Domain Byte Words)as Post.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I Bound p0 W;apply Words;right;pose proof(proj2 Order);unfold contained_word in W;lia. }
apply(covered_frame z t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte (marked_links z tx Links)).
exact(record_frame_owned z t bs pl rows n bo arr tx log builder msg fence first hp (block_key_address bs) 64
Tables Next Ptr Buffer (proj2 Order) Domain Byte Writes).
Qed.
End QaO7.

Module QbwB.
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
Import QFM QcC QY QZ Qbh Qam QaJ Qad Qxt Qd4.
Open Scope N_scope.

 
Lemma linked_low {F}(s t:state 64 F)tx msg:
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
heap_in_range s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros Tx Msg (hp & H & _ & Cap & _) D B G W.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split;[unfold gas_cell;apply W;rewrite frame_slot_offset by lia;lia|].
assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(q & r & Ptr & Slot & Row).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
exists hp,r;split;[unfold heap_ptr_at;now rewrite G|split].
- assert(Off:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;rewrite W;[exact Slot|rewrite frame_slot_offset by lia;lia].
- refine(truncate_row_segments s t hp r Row D B _).
intros b len a Seg Cell.
destruct(proj1 Row)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
apply W;unfold contained_word in Cell;lia. }
intros(A & C);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) C)).
Qed.
End QbwB.

Module QczV.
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
Import Parameters.
Import QPg QFM QbwB QcC QT Qah QU QMg Qee Qcm QaT QbM Qaq QaK Qcv Qa4 QQ QbO QaN Qct QJ Qac Qlp QmC QN QEg QaF.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Import QanQ.

 
Lemma simple2_linked_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec tx msg:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->
let Q:=fun y=>call_records a y tx msg /\heap_in_range y /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
call_records a y tx msg /\heap_in_range y) ->
evaluate(frame_dispatch_call,a)=(None,out) ->call_records a out tx msg.
Proof.
intros Live Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (I & R & St).
split;[exact(call_records_trans a x y tx msg I(call_records_frame x y tx msg SF))|].
split;[apply(same_heap_range x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
destruct(Body h y r Visit Eq Eval Good)as(C & H).
split;[exact C|split;[exact H|]].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj1(Pcl z (set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz & Range & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(call_records_trans a z out tx msg Qz _).
refine(call_records_trans z u out tx msg _ (call_records_frame u out tx msg End)).
refine(linked_low z u tx msg Tx Msg Range D B _ _).
+ apply Keys;cbn;tauto.
+ intros loc Hi;apply Words;lia.
Qed.

Local Example store_in_simple2:List.In 85 simple2_ops. Proof. now left. Qed.
Definition sstore_linked_dispatch {F}:=@simple2_linked_dispatch F 85 store_in_simple2.
End QczV.

Module Qacl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbl QFM QbwB QVW Qa8i QczV QjU QcC QT Qah Qcm QaT QZ Qaq QaI QaC Qb5 Qcv Qa4 QbC QH6 QuT QQ QcP QeT Qab QeM Qct Qan QJ QaY Qac Qag QeR QlY QN Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Definition destruct_leaf p:=neutral_statement p ||
match p with Store a e=>slot_write [104] a e|_=>false end.
Definition destruct_writers:=List.map strlit ["warm_address";"is_account_alive";"get_account";
"move_ether";"emit_transfer_log";"htab_set"].
Definition destruct_calls f:=arithmetic_reader 8 f ||
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f ||
bool_decide(f=strlit "to_address_masked") ||member_name destruct_writers f.
Lemma destruct_checked:invariant_check destruct_leaf destruct_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma destruct_leaf_heap {F}(h x z:state 64 F) ev q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->operand_heap x z.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qag.read_only Qac.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(conj(proj2(store_keeps_bindings _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma destruct_active:keeps_key(strlit "ev")leaves_active opcode=true.
Proof. vm_compute;reflexivity. Qed.

Lemma destruct_quiet:List.forallb evm_quiet_fn destruct_writers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem destruct_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f destruct_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active L))Ev). }
refine(mapped_lexical_check opcode h P destruct_leaf destruct_calls M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(destruct_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply bool_decide_spec in Mask;subst f.
exact(Move x z Mx(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Body Flow)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.


 
Theorem destruct_dispatch_records {F} main(start s t:state 64 F)ev rec tx msg lower:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->heap_in_range s ->
lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros M Stack Site Fetch Fr Gap Low Tx Msg Range Time Writers Run.
refine(simple2_linked_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec tx msg
Stack Site Fetch (path_mapped _ _ _ _ M Site) Fr Gap Low Tx Msg _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Eval in End.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as Gl.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact(proj1 Stack)).
enough(heap_in_range y /\call_records s y tx msg)by tauto.
refine(destruct_flow h y ev (fun u=>heap_in_range u /\call_records s u tx msg) r lower
(path_mapped _ _ _ _ M Hit) Ev Fr _ _ _ Eval Good End).
- intros x z Mx (G & D & B & W) (Hx & Rx).
split;[apply(same_heap_range x z);[now rewrite G|exact Hx]|].
exact(call_records_trans s x z tx msg Rx(linked_low x z tx msg Tx Msg Hx D B ltac:(now rewrite G) W)).
- intros q f args x p ls rt v z In At Here (Hx & Rx).
exact(Writers h q f args x p ls rt v z Hit Eq In At Here Hx Rx).
- split;[apply(same_heap_range s h);[now rewrite Gl|exact Range]|exact(call_records_frame s h tx msg Eq)].
Qed.
End Qacl.

Module QbDS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbHN QaxM Qju QjZ QY QT Qah Qazh Qa9D Qax Qcm QZ Qaq QaK QQ Qt6 Qab QgR Qfq Qaf Qan QJ QN Qad3 QG Qad Qae.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

 
Theorem emitter_band_word input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->
owned_merge_log en ev (fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi [Low|HighA] Layout Run.
{ exact(emitter_older_word input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Hi Low Layout Run). }
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t ret Me Run)as[Same|(x & b & ls & rt & v & y & At & E & Ex & Same)].
{ now rewrite(f_equal fst Same:memory t=memory en). }
assert(Here:calls_here ProofBatch0082.Qazh.log_site(strlit "log_append")ProofBatch0082.Qazh.log_args)by(split;reflexivity).
pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0082.Qazh.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0082.Qazh.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0082.Qazh.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:owned_merge_log x ev P).
{ destruct Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p).
{ intros p [->| ->];right;[exact HighA|rewrite Off;change(scratchStart<=w2n ev)in Pf;lia]. }
rewrite(f_equal fst Same:memory t=memory y).
rewrite(proj2(append_scratch_protected (set_locals ls(dec_clock x)) y ev entry h v P Mx Fr Ptr (proj2 Bound)
Band (or_intror eq_refl) Px Name Log Ex) a (or_introl eq_refl)).
exact(Keep a HighA).
Qed.
End QbDS.

Module QdlI.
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
Import QatA Qa8k QaAN QaSF QbkU QaxM QbDS QLQ QcC QY QT QwD QnR QZ Qaq Qih QaK QQ Qab Qfq QJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem emitter_deletion input ctxt s0 k s en t ev rec tx msg hp ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start (function_body guestFn_emit_transfer_log) en ->
frame_record ev ->active_child en ev ->full_packet s ev rec ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
emit_layout s ev tx msg ->log_header_frame s en ev ->covered_step s en tx msg ->
remaining_links en tx ->heap_in_range en ->
evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
covered_step s t tx msg /\ (forall tab,gas_cell s ev 136=Word tab ->
forall p,deletion_log_cells s tab ev p ->memory t p=memory en p).
Proof.
intros D start M Enter Fr Ev Packet H Msg Tx Seed Header Step Links (h & Ph & Lo & Max & Al) Run.
destruct(Step hp H)as(z & Z & Le & Cover).
pose proof(heap_fold en h z Ph Z)as Id;subst z.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split.
- destruct(transfer_log_frontier en t _ h ret (or_introl eq_refl) Me Ph Al Max Run)as(top & Stop & Align & More & Limit).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(emit_layout_coverage s en ev tx msg hp rec Fr Packet H Seed Header Cover)as Layout.
assert(Keep:forall p,record_word en tx msg p ->memory t p=memory en p).
{ intros p Watch.
refine(emitter_older_word input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max
(record_word_bound en tx msg h Ph ltac:(lia) ltac:(lia) p Watch) _ Run).
destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a [->| ->];apply Clear;auto. }
apply(covered_trans s en t tx msg Step).
intros u Pu;pose proof(heap_fold en h u Ph Pu)as Eq;subst u.
exists top;refine(conj Stop(conj More _)).
intros p W;left;exact(record_word_back en t tx msg h Links Ph Dom Byte Keep p W).
- intros tab Pub p Cell.
destruct Packet as(tab' & ok & on & oo & oc & size & stride & Pub' & R & Order & Own & _).
rewrite Pub in Pub';injection Pub' as <-.
refine(emitter_band_word input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max _ _ Run).
+ pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Cell as[->|[->|B]];try(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(deletion_log_band s ev hp tab ok on oo oc size stride H R Order p B)as[Low|High];[left|right];lia.
+ destruct Own as(l & data & n & cap & Slot & (Data & Len & Size) & Low & Gap & Pos & Fit & End & Clear).
destruct Header as(A & Words).
exists l,data,n,cap;rewrite A;split;[exact Slot|split].
* unfold vector_words;rewrite !Words by(first[exact Slot|cbn;auto]);auto.
* refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros a [->| ->];apply Clear;[exact Cell|now left].
Qed.
End QdlI.

Module Qa0x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QaO7 QatA Qacl QdlI Qa8k QaSF QaIN QjU QcC QY QT Qah QwD Qcm Qaq Qih QaK Qak QQ Qab Qan QJ Qag Qaa QN Qha Qa7 QG Qad.
Import QaAN.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Definition deletion_prefix {F}(s x:state 64 F)ev tx msg :=
covered_step s x tx msg /\ (forall tab,gas_cell s ev 136=Word tab ->
forall p,deletion_log_cells s tab ev p ->memory x p=memory s p).

Lemma deletion_prefix_data {F}(s x y:state 64 F)ev tx msg:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
deletion_prefix s x ev tx msg ->deletion_prefix s y ev tx msg.
Proof.
intros D A B (Cov & Cells);split.
- exact(covered_trans s x y tx msg Cov (covered_data x y tx msg D A B)).
- rewrite(f_equal fst D:memory y=memory x);exact Cells.
Qed.

Lemma deletion_emit_call input ctxt s0 k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start opcode h ->frame_record ev ->active_child h ev ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->emit_layout s ev tx msg ->log_header_frame s x ev ->
sourceBase<=w2n bs ->indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->
lreach opcode h q x ->calls_here q(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
deletion_prefix s x ev tx msg ->heap_in_range z /\deletion_prefix s z ev tx msg.
Proof.
intros D start Root Fr Ev H Msg Tx Packet Seed Header Floor Tables Trail Here En Call Pre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(lreach_reached _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active At))Ev)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct Tables as((top & old & fresh & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _) & _ & _ & Links).
assert(Range:heap_in_range y).
{ exists top;split;[exact Ptr|split;[lia|exact(conj Hi A)]]. }
destruct(deletion_prefix_data s x y ev tx msg eq_refl eq_refl eq_refl Pre)as(Cov & Cells).
destruct(emitter_deletion input ctxt s0 k s y z ev rec tx msg hp v D M
(reached_trans _ _ _ _ _ _ Root Into) Fr Ex Packet H Msg Tx Seed Header Cov
(mark_links_data x y tx eq_refl eq_refl eq_refl (marked_links x tx Links)) Range Call)as(Post & Keep).
destruct(transfer_log_frontier y z _ top v (or_introl eq_refl) Mx Ptr A Hi Call)as(fin & Stop & Align & More & Limit).
split;[exists fin;split;[exact Stop|split;[lia|exact(conj Limit Align)]]|].
split;[exact Post|intros tab Pub a Cell].
exact(eq_trans(Keep tab Pub a Cell)(Cells tab Pub a Cell)).
Qed.
End Qa0x.

Module Qbz3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QiE Qiz Qb7 QT Qd7 Qav Qax QaxD Qak Qpq QiP QQ QcP QcO Qp3 Qai Qcle Qaf QJ QP5 Qaa QN Qj0 QG.
Open Scope N_scope.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example opcode_scratch_checker:
excludes_site sp_unsafe neutral opcode=true /\
check_live false opcode=true /\directly_safe opcode.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst evaluate.

Theorem opcode_witness_scratch_cap {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached opcode en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & Mark).
destruct opcode_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order opcode en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.



Theorem returning_opcode_witness_separate input ctxt initial k en s t value a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start opcode en ->
reached opcode en after_block_read s ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_code _ _ (proj1 Map) _ _ Pro)as Code.
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(opcode_witness_scratch_cap en s (w2n a)Code Order Read)as(fp & sp & Fp & Sp & Range).
destruct(reached_account_witness_heap start s Map Base Visit)as(hp & Heap & _ & Fit & _).
destruct nibble_global_sources as(Only & Observe & Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D)as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf & Buf & End).
exact(reached_witness_high_cell input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp (proj2 Range) Releases Pairs Low Buf ltac:(lia)Run).
Qed.


Theorem destruct_witness_cell input ctxt initial k en a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start opcode en ->scratchStart<=w2n a ->
scratch_order(w2n a)(globals en) ->
forall root s t result,reached opcode en root s ->
evaluate(root,s)=(result,t) ->lower<=clock t ->returning_witness_read_cell root s a.
Proof.
intros D start U P At High Order root s t result Site Run Cut x y rv Path Read.
exact(returning_opcode_witness_separate input ctxt initial k en x y rv a lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Path Run Read))
At (reached_trans _ _ _ _ _ _ Site Path) High Order Read).
Qed.
End Qbz3.

Module QaAj.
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
Import Qpu Qbz3 Qa8k QY QT Q2f Qav QaT QZ Qak QQ QcP QcQ Qp3 Qai QJ Qac Qaa QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).



Definition header_watch (ev l p:word 64):=
p=(ev+n2w 88)%w \/exists i,List.In i [0;8;16] /\p=(l+n2w i)%w.

Lemma watch_header {F}(s t:state 64 F)ev l:
gas_cell s ev 88=Word l ->
(forall p,header_watch ev l p ->memory t p=memory s p) ->log_header_frame s t ev.
Proof.
intros Slot Keep;split;[apply Keep;now left|].
intros q Q i I;rewrite Slot in Q;injection Q as <-;apply Keep;right;exists i;auto.
Qed.

Definition prefix_watch (ev rec l p:word 64):=
header_watch ev l p \/p=(ev+n2w 136)%w \/
(scratchStart<=w2n p /\w2n rec<=w2n p /\w2n p+8<=w2n ev).

Lemma header_witness input ctxt initial k main start (h o:S) root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
reached main start frame_dispatch_call o ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,prefix_watch ev rec l p ->scratchStart<=w2n p /\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w) /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
returning_witness_read_cell q x p.
Proof.
intros D boot Sys Hit U P Site Eq (N & ((Exec & Packet & Bank & Slot) & _) & _) Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(frame_dispatch_call,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (reached_subrun_clock _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(cut_dispatch_arenas boot o lower M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Sys Site) Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
destruct Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct Packet as((tab & keys & nodes & ord & max & size & stride & _ & _ &
(Low & O & Nk & Kt & Te) & (l0 & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _) & _).
rewrite Slot in Read;injection Read as <-;specialize(Head l Slot).
destruct(nested_frame_geometry _ _ _ N)as(((Pf & Roof & _) & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Band:w2n sp<=w2n p /\scratchStart<=w2n p /\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w)).
{ destruct Watch as[[->|(i & I & ->)]|[->|(Hp & Rp & Ep)]].
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now left]].
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|left;lia]].
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now right]].
- split;[lia|split;[exact Hp|left;exact Ep]]. }
destruct Band as(Below & Hi & Place);split;[exact Hi|split;[exact Place|]].
apply(destruct_witness_cell input ctxt initial k h p lower D U P (reached_trans _ _ _ _ _ _ Sys Hit) Hi).
rewrite(f_equal (@globals 64 _) Eq:globals h=globals o);exists fp,sp;auto.
Qed.
End QaAj.

Module Qa0y.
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
Import QaAj QY QwD Qaq Qih Qi0 Qam Qad.
Open Scope N_scope.

 
Lemma deletion_cell_location {F}(s:state 64 F)ev rec l hp tab a:
full_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->
gas_cell s ev 88=Word l ->gas_cell s ev 136=Word tab ->
deletion_log_cells s tab ev a ->
prefix_watch ev rec l a \/
exists b len,relocated_segment s ev b len /\contained_word b len a.
Proof.
intros P Fr H Slot Pub Cell.
pose proof P as(tab0 & ok & on & oo & oc & size & stride & Pub0 & R & Order & Own & Rec & Head & _).
rewrite Pub in Pub0;injection Pub0 as <-.
destruct Cell as[->|[->|B]];[left;left;now left|left;right;now left|].
destruct(deletion_log_band s ev hp tab ok on oo oc size stride H R Order a B)as[Low|High].
- right;refine(packet_heap_reserved s ev rec hp a (full_pair s ev rec P) Fr H _ Low).
left;exists tab;exact(conj Pub(or_intror(or_intror B))).
- left;right;right.
destruct Own as(l' & data & n & cap & Read & _ & _ & Gap & _).
rewrite Slot in Read;injection Read as <-;specialize(Head l Slot).
destruct Order as(Lo & ON & NK & KT & TE).
destruct B as[Header|(ns & c & Small & V & C & Range)];[lia|].
destruct R as(keys & nodes & ord & pos & next & root & tag & cap' & (_ & Hd & Lay & _) & _ & _ & _ & _ & _ & _ & Cb & _ & _ & _ & _ & _ & _ & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & V40) & _).
assert(VN:gas_cell s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as <-.
destruct Place as[(_ & -> & _)|(_ & _ & End & h & Ptr & Bound & Max)].
+ lia.
+ change(w2n h<=scratchStart)in Max.
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap'))by exact(proj2(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
End Qa0y.

Module QbgG.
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
Import Qdu Qaw QFM Qa3 QY QT QU Qj3 QyD QZ QaD Qdh QQ Qac QbL QkB QarL Qbh QaH QN Qam Qar QaoJ QaJ Qad Qbe QaS.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Lemma call_records_set {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/
exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
List.In item fresh /\leaf_table_slot s tx(record_offset spec)(table_address item)) ->
mapped s ->state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "t")(table_address item) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->
call_records s t tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec & _ & _ & I & _)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_segment en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)(proj2(proj1 Group item In)) b len Ob) Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Exit,<-Entry;exact D.
- change(be(state_frame t)=be(state_frame s));rewrite Exit,<-Entry;exact B.
- unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ destruct Where as[Old|[W|(sp & Sp & Off & It & Sl)]].
- rewrite map_app in ND;exact(nodup_app_distinct old fresh item q (proj1(nodup_app_inv _ _ ND)) Old Iq).
- intro E;apply(nodup_app_distinct (old++fresh) warm q item ND (in_or_app _ _ _ (or_intror Iq)) W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member _ Sl (proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Lemma call_records_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset spec)name,s)=(None,t) ->
call_records s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post Member Off M A Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & T & K & V & Entry & Body & Exit).
refine(call_records_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.

Lemma call_records_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
call_records s t tx msg.
Proof.
intros(hp & old & fresh & warm & Lay) Post M Run.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & rest & Eq & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
refine(call_records_set s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QbgG.

Module QaJv.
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
Import QkH Qdu QaA QFM QbgG QbsY Qb7 Qas QT QU Qap Qak QLv Qgn QGZ QQ QcP Qtl Qp3 QGz QTk Qab Qai Qhy QJ Qac Qaa Qbh QaH QFw QN QG QaJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).

Definition records_effect(s t:state 64 F):=RM t /\call_records s t tx msg.
Lemma records_frame(s t:state 64 F):RM s ->state_frame t=state_frame s ->records_effect s t.
Proof. intros R E;exact(conj(proj1(query_frame bs pl rows n bo arr tx log builder msg fence first s t R E))(call_records_frame s t tx msg E)). Qed.
Lemma records_trans(s u t:state 64 F):records_effect s u ->records_effect u t ->records_effect s t.
Proof. intros(_ & A)(B & C);exact(conj B(call_records_trans s u t tx msg A C)). Qed.
Lemma records_heap_words(s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->records_effect s t.
Proof. intros A B H D E Keep;exact(conj B(call_records_heap s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma records_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
records_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T & _) & K).
split;[split;[exact T|]|exact K].
exact(call_records_read s t bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key
R T (or_introl eq_refl) (or_introl eq_refl) M A Run).
Qed.
Local Abbreviation Q:=records_effect.
Local Abbreviation Move:=records_frame.
Local Abbreviation Join:=records_trans.

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma records_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(conj Tz(call_records_block mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma records_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(records_mark true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(records_mark false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(records_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.

Theorem account_records_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(records_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(records_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End QaJv.

Module QbMJ.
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
Import Qbl QaJv QT QU Qap Qak QGZ QQ QcP Qtl Qp3 QTk Qab Qai QJ Qaa QPJ QaH QFw QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Import ListNotations.
Theorem alive_records_effect input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:records_effect bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(records_frame bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(records_trans bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(records_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_is_account_alive) en Me _
x y key _ At (proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp)
(account_block_key_frame_k en x bs key eq_refl Kb) eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' & nib & Found & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in Found;injection Found as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(records_heap_words bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(records_trans bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp & _ & _ & _ & Hp & _).
pose proof(runtime_tables_data y last bs pl rows n bo arr tx log builder msg fence first (proj1 Mid) Data Dom Byte)as Tlast.
lazymatch goal with |- records_effect _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>
refine(records_trans bs pl rows n bo arr tx log builder msg fence first y last fin _
(records_frame bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl)) end.
refine(records_heap_words bs pl rows n bo arr tx log builder msg fence first y _ hp (proj1 Mid)
Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.

Import QaY3 Qi5 Qa6 Qae.
Theorem alive_lookup_effect input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,storage_key_order bs tx ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
has_word en(strlit "addr")key ->lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R & Cache & I).
pose proof(scoped_optional_high input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D (Qaa.reached_trans _ _ _ _ _ _ Visit At) U P ltac:(lia) Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(lookup_indexes_data y);assumption.
Qed.
End QbMJ.

Module QcSI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ QiK Qpu Qas QHO Qel QT Qm6 QZ Qmg QqL QV7 QgM QXS QQ QYO QcQ Qea QSj QjA QtG QJ QN Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Lemma destruct_pop {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key bd ls rt v:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
QJ.entry_call s (strlit "stack_pop")[] bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b (set_var key v(set_locals(locals s)z)).
Proof.
intros Ms (N & Ix & LF & LH) Entry Body.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation (panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s root stack ev rec tail l bs tx msg fence first Ms N(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt (Some(panSem.Return v)) z (reached_root _ _)(conj Lx Cx)Entry Body Logic.I)as(Lz & Cz).
destruct(banked_stack_invocation (panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s o ev rec(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Ms Fr Gap Se(conj eq_refl eq_refl)s bd ls rt (Some(panSem.Return v)) z (reached_root _ _)(conj(proj1 Lx)Ox)Entry Body Logic.I)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma destruct_mask {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key es bd ls rt v:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
QJ.entry_call s (strlit "to_address_masked")es bd ls rt ->
evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b (set_var key v(set_locals(locals s)z)) /\v=ValWord(ev+n2w 240)%w.
Proof.
intros Ms (N & Ix & LF & LH) Entry Body.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Entry as(vs & A & L & _).
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
split;[|reflexivity].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma destruct_stack {F} (s z o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p:
checked_effects(effect_function stack_effect 2)p=true ->
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(p,s)=(None,z) ->
mapped z /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z.
Proof.
intros C M (N & I & LF & LH) E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof(checked_stack_keep s z o root stack ev rec tail l bs tx msg fence first p 2 None C M N I E Logic.I)as J.
pose proof(indexed_stack_phrase_flow p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first C M Fr(conj(proj1 LF)LH)E Logic.I)as K.
pose proof(linked_phrase_flow p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b C M Fr LF E Logic.I)as L.
exact(conj(mapped_preserved _ _ _ _ E M)(conj N(conj J(conj L(proj2 K))))).
Qed.
End QcSI.

Module Qa9N.
Import asm.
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
Import QpE QaA Qpu QFM QbgG QaA6 Qas QY QT QU QOk QdR Qaq QaK QQ QcQ Qbz Qac QbE Qbx QaH QN Qar QaJ Qc7 QhI Qbe.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.


Definition warm_event {F}(s t:state 64 F) tab addr:Prop:=
state_frame t=state_frame s \/
exists en fin rv,state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")addr /\has_word en(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin).

Lemma warm_event_frame {F}(s t en fin:state 64 F)tab addr:
state_frame en=state_frame s ->state_frame t=state_frame fin ->
warm_event en fin tab addr ->warm_event s t tab addr.
Proof. unfold warm_event;intros E Fm;rewrite <-E,Fm;trivial. Qed.

Lemma warm_address_event {F}(s t:state 64 F) ev r addr ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
warm_event s t (table_address r) addr.
Proof.
intros Fr M Ev S168 Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
right;exists en,fin,rv;exact(conj eq_refl(conj(eq_trans EndFrame Inner)(conj eq_refl(conj eq_refl(conj eq_refl SetCall))))).
Qed.

Lemma warm_after_event {F}(s t:state 64 F) ev r addr c ret:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
warm_event s t (table_address r) addr.
Proof.
intros Fr M Ev S168 Addr C Run.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
exact(warm_event_frame s t en fin _ _ eq_refl(eq_trans EndFrame Inner)
(warm_address_event en fin ev r addr rv Fr M Ev S168 eq_refl WCall)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;now left.
Qed.

Lemma bal_warm_records {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
call_records s t tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr C E Post.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_event_frame s t en z _ _ eq_refl Ft
(warm_after_event en z ev a (ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(call_records_frame s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(gas_cell s msg 152=Word(table_address item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(call_records_set s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End Qa9N.

Module QdlJ.
Import asm.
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
Import Qpu QFM QbgG QOh Qa9N Qas QY QT QU QdR QZ QQ QcQ QhL QaH QzQ QN Qar Qark QaJ Qbe Qae.
Import QWp Qi5 Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.



Lemma destruct_warm {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\call_records s t tx msg /\
(forall x,w2n heap_limit<=w2n x ->memory t x=memory s x).
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(warm_address_rj2 s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr
Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_ & Post & It).
pose proof(warm_address_cache s t ev bs pl rows n bo arr tx log builder msg fence first (block_key_address bs) a _ rv
Fr RM (proj1(proj2(proj1 LH))) M Act S168 S152 Addr E)as Cache.
refine(conj (conj Post(conj Cache It))(conj _ (warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(warm_address_event s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(call_records_frame s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(gas_cell s msg 152=Word(table_address item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(call_records_set s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QdlJ.

Module QaG5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QFM QbMJ Qacl QcSI QdlJ QjU Qdy QcC Qel QT QU Qh3 QuM Qap QaT QZ Qcj Qlr QQ Qgz QcQ Qea Qab Qai QlH QdS Qan QJ QhL Qg2 Qac Qag Qbx QkA Qaa QaH QN Qa7 QG Qae.
Import Qi5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Import ListNotations.
Definition destruct_paid:=Eval cbv [Qgz.site function_body guestFn_op_selfdestruct body] in Qgz.site [right_seq;nested;nested;nested;nested;right_seq;right_seq] opcode.

Import Qbl QMj Qvv QkO QhH QY QaK.
Lemma paid_charge_words {F}(m d:state 64 F) ev args:
mapped m ->active_child m ev ->
evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->
forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay x H1 H2.
destruct(returning_local_call m d None _ _ Pay)as(p & ls & rt & v & z & En & Run & Eq & _).
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qvv.charge_lookup)as ->.
rewrite(f_equal (@memory 64 _) Eq:memory d=memory z).
exact(proj2(charge_gas_frame (set_locals ls(dec_clock m)) z ev v A Run)x H1 H2).
Qed.

Lemma destruct_paid_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site f args ->
List.In f destruct_writers ->
exists d,mapped d /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d /\
has_word d(strlit "beneficiary")(ev+n2w 240)%w /\
(forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h destruct_paid d /\lreach destruct_paid d site x.
Proof.
intros M B At Here Kind.
apply lreach_seq_inv in At;destruct At as[[-> _]|[No|(s & Stat & Pop)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Stat with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack h s o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck M B Stat)as(Ms & Bs);clear Ck end.
apply lreach_deccall_inv in Pop;destruct Pop as[[-> _]|(p & ls & rt & v & z & En & Call & Sh & Rt & Mask)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
pose proof(destruct_pop s z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "bv")p ls rt v Ms Bs En Call)as B1.
set(u:=set_var (strlit "bv") v(set_locals(locals s)z))in *.
assert(M1:mapped u)by exact(mapped_preserved _ _ _ _ Call Ms).
apply lreach_deccall_inv in Mask;destruct Mask as[[-> _]|(p1 & ls1 & rt1 & v1 & z1 & En1 & Call1 & Sh1 & Rt1 & Read)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(destruct_mask u z1 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
(strlit "beneficiary")_ p1 ls1 rt1 v1 M1 B1 En1 Call1)as(B2 & ->).
set(w:=set_var (strlit "beneficiary")(ValWord(ev+n2w 240)%w)(set_locals(locals u)z1))in *.
assert(M2:mapped w)by exact(mapped_preserved _ _ _ _ Call1 M1).
apply lreach_deccall_inv in Read;destruct Read as[[-> _]|(p2 & ls2 & rt2 & v2 & z2 & En2 & Call2 & Sh2 & Rt2 & Gas)].
{ destruct Here as[Bad _];destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];discriminate Bad. }
destruct(reader_keep w z2 (strlit "is_warm_address") _ _ _ _ _ ltac:(vm_compute;reflexivity) (proj1 M2) En2 Call2)as(Mem & Gl).
destruct(evaluate_invariants _ _ _ _ Call2)as(D & _ & Byte & _).
apply Qlr.lreach_dec in Gas;destruct Gas as[[-> _]|(cost & Cost & Ax)];[contradiction|].
set(y:=set_var (strlit "gas_cost")cost(set_var(strlit "warm")v2(set_locals(locals w)z2)))in *.
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ Call2 M2).
assert(Eq:memory_globals y=memory_globals w)by(change((memory z2,globals z2)=(memory w,globals w));now rewrite Mem,Gl).
pose proof(bal_inv_data o w y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq D Byte B2)as By.
assert(Ay:has_word y(strlit "beneficiary")(ev+n2w 240)%w).
{ unfold has_word,y,w;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;repeat destruct(decide _);try reflexivity;congruence. }
apply lreach_seq_inv in Ax;destruct Ax as[[-> _]|[No|(m & Adj & Debit)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Adj with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack y m o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck My By Adj)as(Mm & Bm);clear Ck end.
assert(Am:has_word m(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Adj with evaluate(?q,_)=_=>unfold has_word;rewrite(keeps_local_sound (strlit "beneficiary")(q,y)ltac:(vm_compute;reflexivity) None m Adj(or_introl eq_refl));exact Ay end. }
apply lreach_seq_inv in Debit;destruct Debit as[[-> _]|[No|(d & Pay & Next)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
lazymatch type of Pay with evaluate(?q,_)=_=>
assert(Ck:checked_effects(effect_function stack_effect 2)q=true)by(vm_compute;reflexivity);
destruct(destruct_stack m d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b q Ck Mm Bm Pay)as(Md & Bd);clear Ck end.
assert(Ad:has_word d(strlit "beneficiary")(ev+n2w 240)%w).
{ lazymatch type of Pay with evaluate(?q,_)=_=>unfold has_word;rewrite(keeps_local_sound (strlit "beneficiary")(q,m)ltac:(vm_compute;reflexivity) None d Pay(or_introl eq_refl));exact Am end. }
assert(Path:reached opcode h destruct_paid d).
{ assert(Shape:One=shape_of cost)by(cbn[eval]in Cost;injection Cost as <-;reflexivity).
lazymatch type of Stat with evaluate(?q,_)=_=>
lazymatch type of Pay with evaluate(?p,_)=_=>
lazymatch type of Adj with evaluate(?adj,_)=_=>
set(t3:=Seq p destruct_paid);
set(t2:=Seq adj t3);
set(t1:=Dec(strlit "gas_cost")One(panLang.Const(n2w 5000))t2);
set(t0:=DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local(strlit "beneficiary")]t1);
set(tm:=DecCall(strlit "beneficiary")One(strlit "to_address_masked")[Var Local(strlit "bv")]t0);
set(tp:=DecCall(strlit "bv")(Comb[One;One;One;One])(strlit "stack_pop")[]tm);
pose proof(lrs _ _ _ _ _ _ (lr0 _ _)(l_seqr q tp h s Stat))as P0;
pose proof(lrs _ _ _ _ _ _ P0(l_cont _ _ _ _ _ _ _ _ _ _ _ En Call Sh Rt))as P1;
pose proof(lrs _ _ _ _ _ _ P1(l_cont _ _ _ _ _ _ _ _ _ _ _ En1 Call1 Sh1 Rt1))as P2;
pose proof(lrs _ _ _ _ _ _ P2(l_cont _ _ _ _ _ _ _ _ _ _ _ En2 Call2 Sh2 Rt2))as P3;
pose proof(lrs _ _ _ _ _ _ P3(l_dec _ _ _ _ _ _ Cost Shape))as P4;
pose proof(lrs _ _ _ _ _ _ P4(l_seqr adj t3 y m Adj))as P5;
exact(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ P5(l_seqr p destruct_paid m d Pay)))
end end end. }
exists d;refine(conj Md(conj Bd(conj Ad(conj _ (conj Path Next))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Es:active_child s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:active_child u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:active_child m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
pose proof(proj2(operand_words s ev (strlit "stack_pop") [] 1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I))as PopW.
pose proof(proj2(operand_words u ev (strlit "to_address_masked") _ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I))as MaskW.
assert(Hs:memory s=memory h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>
exact(f_equal fst(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) h s _ (proj1 M) Stat)) end. }
assert(Hm:memory m=memory y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>
exact(f_equal fst(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) q ltac:(vm_compute;reflexivity) y m _ (proj1 My) Adj)) end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal (@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:operand_untouched ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(paid_charge_words m d ev _ Mm Em Pay loc (Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),Hm.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),Hs;reflexivity.
Qed.

Lemma destruct_warm_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x /\
has_word x(strlit "beneficiary")(ev+n2w 240)%w /\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B At Here.
destruct(destruct_paid_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here (or_introl eq_refl))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[Branch|(later & _ & No)]];[contradiction| |].
2:{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
apply lreach_if_inv in Branch;destruct Branch as[[-> _]|(flag & _ & Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(call_leaf _ _ _ _ _ Step)as(-> & ->).
exact(conj Bd(conj Ad(eq_sym(proj2 Here)))).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.


Lemma destruct_warm_entry {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:
mapped x ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
w2n sponge_frontier<=w2n bs ->
has_word x(strlit "beneficiary")(ev+n2w 240)%w ->
QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")] body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
heap_in_range z /\call_records x z tx msg /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\(forall p,w2n heap_limit<=w2n p ->memory z p=memory x p).
Proof.
intros Mx Bx Floor Addr En Run.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(destruct_warm y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run)as(R & W & High).
refine(conj _ (conj(call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)W)(conj R High))).
destruct (proj1 R) as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.

Lemma destruct_warm_return {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
heap_in_range z /\call_records x z tx msg /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\(forall p,w2n heap_limit<=w2n p ->memory z p=memory x p).
Proof.
intros M B Floor At Here En Run.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
exact(destruct_warm_entry x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Bx Floor Addr En Run).
Qed.

Theorem destruct_after_warm {F} main(start s t:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.tl destruct_writers) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros M Site Fetch B Floor Time Writers Run.
pose proof B as(N & (X & _) & (Stack & RM & _) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct RM as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
assert(Range:heap_in_range s).
{ exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]]. }
change(w2n hp<=scratchStart)in Lim.
refine(destruct_dispatch_records main start s t ev rec tx msg lower M Stack Site Fetch Fr Gap
(executing_stack_floor s ev rec(proj1 X)) ltac:(lia) ltac:(lia) Range Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
- destruct(destruct_warm_return h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z
(path_mapped _ _ _ _ M Hit)(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here En Call)as(H & R & _).
exact(conj H(call_records_trans s x z tx msg Rx R)).
- exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound).
Qed.

Lemma destruct_alive_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\has_word x(strlit "beneficiary")(ev+n2w 240)%w /\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B Floor At Here.
destruct(destruct_paid_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here
(or_intror(or_introl eq_refl)))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
assert(Post:lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\has_word u(strlit "beneficiary")(ev+n2w 240)%w).
{ destruct(ifskip_none _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(returning_local_call d u None _ _ Call)as(p & ls & rt & v & z & En & Run & Eq & Loc).
destruct(destruct_warm_entry d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & _ & R & _).
split;[apply(lookup_indexes_data z);[exact R|exact(f_equal (@memory_globals _)Eq)|exact(f_equal (@memaddrs 64 _)Eq)|exact(f_equal (@be 64 _)Eq)]|].
unfold has_word;rewrite Loc;exact Ad.
- destruct Bd as(_ & _ & (_ & R & _) & LH).
exact(conj (proj1 LH) Ad). }
apply Qlr.lreach_dec in Later;destruct Later as[[-> _]|(orig & _ & Alive)];[contradiction|].
apply lreach_deccall_inv in Alive;destruct Alive as[[-> ->]|(p & ls & rt & v & z & _ & _ & _ & _ & No)].
- destruct Post as(R & Key).
split;[apply(lookup_indexes_data u);[exact R|reflexivity|reflexivity|reflexivity]|].
split;[|exact(eq_sym(proj2 Here))].
exact(has_word_set_other u u (strlit "originator") (strlit "beneficiary") orig _ ltac:(discriminate) Key).
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);vm_compute;reflexivity.
Qed.


Theorem destruct_after_alive input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
unpaired_releases_from QG.entry_call boot lower ->saved_pair_words QG.entry_call boot lower ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f (List.tl(List.tl destruct_writers)) ->lreach opcode h site x ->calls_here site f args ->
heap_in_range x ->call_records s x tx msg ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
heap_in_range z /\call_records s z tx msg) ->
evaluate(frame_dispatch_call,s)=(None,t) ->call_records s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Floor Time Writers Run.
refine(destruct_after_warm main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq [<-|Other] At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(destruct_alive_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh
(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Floor At Here)as((R & Cache & I) & Addr & ->).
pose proof(lreach_reached _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ Mh Atx)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(nested_frame_geometry _ _ _ (proj1 B))as(((Pf & Rf & _) & _) & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(read_indexes_state_frame x y bs tx eq_refl I)as(Tx & Bl).
destruct(alive_records_effect input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Call Bound Floor (ev+n2w 240)%w (or_introl(conj Tx(conj Hi Fit))) (or_introl(conj Bl(conj Hi Fit))) eq_refl
(runtime_msg_state_frame x y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Post & W).
split;[|exact(call_records_trans s x z tx msg Rx(call_records_trans x y z tx msg (call_records_frame x y tx msg eq_refl)W))].
destruct Post as(hp & _ & _ & _ & Hp & Al & Lim & BT & TF & FM & MF & FH & _).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QaG5.

Module QcSJ.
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
Import Qpu Qacl QaG5 Q9L Qdy QY QT Qah QU Qcm QuM Qap QZ QaK Qq1 Qi5 QatS Qlr QQ Qgz QcQ Qbz Qan QJ Qac Qag Qbx QkA QN Qa7 Qc7 QhI Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Definition destruct_alive:=Eval cbv [Qgz.site destruct_paid] in Qgz.site [right_seq;nested] destruct_paid.

Lemma destruct_origin (h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:
mapped h ->state_frame h=state_frame o ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
target_location o ev msg bs ->w2n sponge_frontier<=w2n bs ->
lreach opcode h site x ->calls_here site f args ->List.In f (List.tl destruct_writers) ->
exists y key,mapped y /\lookup_indexes y bs pl rows n bo arr tx log builder msg fence first /\
has_word y(strlit "beneficiary")(ev+n2w 240)%w /\has_word y(strlit "originator")key /\
separated_block_account_key bs key /\reached opcode h destruct_alive y /\lreach destruct_alive y site x.
Proof.
intros M Eq B (pm & key & Ptr & Cell & Key & Loc) Floor At Here In.
destruct(destruct_paid_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here
(or_intror In))as(d & Md & Bd & Ad & Keep & Path & Next).
unfold destruct_paid in Next.
apply lreach_seq_inv in Next;destruct Next as[[-> _]|[No|(u & Warm & Later)]];[contradiction| |].
{ exfalso;refine(ncall_reach _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(mapped_preserved _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N & (_ & _ & Obs) & ((Act & _) & R & _) & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Eu:active_child u ev).
{ unfold active_child in *.
lazymatch type of Warm with evaluate(?q,_)=_=>
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(q,d)(proj1 Md) eq_refl None u Warm);exact Act end. }
assert(Post:lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\
has_word u(strlit "beneficiary")(ev+n2w 240)%w /\gas_cell u msg 32=gas_cell d msg 32 /\
(forall p,w2n heap_limit<=w2n p ->memory u p=memory d p)).
{ destruct(ifskip_none _ _ _ _ Warm)as(flag & _ & [(_ & Call)|(_ & ->)]).
- destruct(returning_local_call d u None _ _ Call)as(p & ls & rt & v & z & En & Run & End & Locals).
destruct(destruct_warm_entry d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z
Md Bd Floor Ad En Run)as(_ & W & J & High).
split;[apply(lookup_indexes_data z);[exact J|exact(f_equal (@memory_globals _)End)|exact(f_equal (@memaddrs 64 _)End)|exact(f_equal (@be 64 _)End)]|].
split;[unfold has_word;rewrite Locals;exact Ad|].
unfold gas_cell;rewrite(f_equal (@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(J & Au & Msg & High).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Pu:gas_cell u ev 112=panSem.Word pm).
{ unfold gas_cell;rewrite High,Keep,(f_equal (@memory 64 _)Eq:memory h=memory o);[exact Ptr|now right|].
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Cu:gas_cell u pm 32=panSem.Word key).
{ destruct Loc as[->|Top].
- rewrite Msg;unfold gas_cell;rewrite Keep,(f_equal (@memory 64 _)Eq:memory h=memory o);[exact Cell|left].
destruct R as(hp & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Fit & Cap & _).
change(w2n hp<=scratchStart)in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;rewrite High;[rewrite Obs;[exact Cell|]|change(w2n heap_limit)with scratchStart;lia].
split;[now right|intro Bad;rewrite Bad,frame_slot_offset in Top by(pose proof(w2n_lt ev);lia);lia]. }
apply Qlr.lreach_dec in Later;destruct Later as[[-> _]|(orig & LoadOrig & Alive)];[contradiction|].
assert(Arg:orig=ValWord key).
{ refine(loaded_word u _ (pm+n2w 32)%w key orig _ Cu LoadOrig).
pose proof(frame_slot_read u ev 112 pm Eu (scalar_frame_access u ev 112 Mu Fr ltac:(lia) eq_refl) Pu)as Get.
change(eval u(Op asm.Add[frame_slot 112;panLang.Const(n2w 32)])=Some(ValWord(pm+n2w 32)%w)).
cbn[eval extra.OPT_MMAP];rewrite Get;cbn;rewrite (proj1 WORD_ADD_0);reflexivity. }
subst orig.
exists (set_var(strlit "originator")(ValWord key)u),key.
split;[exact Mu|split;[apply(lookup_indexes_data u);[exact J|reflexivity|reflexivity|reflexivity]|]].
refine(conj _ (conj _ (conj Key (conj _ Alive)))).
3:{ unfold destruct_paid in Path.
lazymatch type of Path with reached _ _ (Seq ?q (Dec ?name ?sh ?e ?tl)) _=>
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;
exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl)) end. }
- exact(has_word_set_other u u (strlit "originator") (strlit "beneficiary") (ValWord key) _ ltac:(discriminate) Au).
- exact(has_word_set_same u u _ _).
Qed.
End QcSJ.

Module Qa27.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qdu QaA Qali QT QU QaY3 Qap QQb Qak QL8 QL7 QLv QWH QD4 Qi5 Qsl QQ QcP Qa6 QGz QcbT Qab Qai Qhy QJ QaOa QhL Qg2 Qac Qbx Qaa Qbh QaH QN QG Qaz QaJ Qad Qbk.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem scoped_heap_prestate input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R st ->linked_account_reads st tx ->heap_block_read st bs target ->linked_code_cache st tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start At0 U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv (reached_root block_lookup_tail st) (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply runtime_msg_state_frame;[exact Eq|exact Tables]|exact(conj(linked_cache_state_frame st last _ _ Eq Cache)(read_indexes_state_frame st last _ _ Eq(conj Acc(forget_block_read_position st bs target Block))))].
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(heap_block_read_returns_index en fin bs pl rows n bo arr tx log builder msg fence first target v Re(heap_block_read_frame st en bs target Entry Block) Me Key Mark)as(Rf & Bf).
pose proof(block_mark_keeps_account_index en fin bs pl rows n bo arr tx log builder msg fence first v Re (account_reads_frame st en tx Entry Acc) Me Mark)as Af.
pose proof(block_account_mark_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(linked_cache_state_frame st en _ _ Entry Cache) Me Mark)as Cf.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(scoped_witness_read_indexes input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(Qaa.reached_trans _ _ _ _ _ _ At0 AtW)U P (runtime_msg_state_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(read_indexes_state_frame fin before _ _ Next(conj Af Bf))(linked_cache_state_frame fin before _ _ Next Cf) Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rw]|exact(conj(linked_cache_state_frame done_ last _ _ Exit Cw)(read_indexes_state_frame done_ last _ _ Exit Iw))].
Qed.

 
Theorem scoped_optional_heap input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account_optional)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock result ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx buf ->heap_account_read true ex tx target ->heap_block_read ex bs target ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->
evaluate(function_body guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->
runtime_message_tables result bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache result tx buf /\read_indexes result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C A B Order Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(returning_sequence(mark_read_call 8 "addr")_ ex result rv eq_refl Run1)as(after & Mark & Tail).
assert(AtA:reached QG.entry_call start(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(function_body guestFn_get_account_optional)ex(after_account_mark(function_body guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:state_frame mark=state_frame ex)by reflexivity.
assert(Ca:linked_code_cache after tx buf).
{ exact(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.

assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(heap_account_read_mark true mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_account_read_frame true ex mark tx target Entry A) Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_heap_block mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_block_read_frame ex mark _ _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj(forget_account_read_position false after tx target Aa)(forget_block_read_position after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(heap_account_read_mark false m z bs pl rows n bo arr tx log builder msg fence first target Rm (heap_account_read_frame false after m tx target Fm Aa) M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_heap_block m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(heap_block_read_frame after m _ _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(scoped_heap_prestate input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(Qaa.reached_trans _ _ _ _ _ _ At Where) U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 Read TimeIn)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
Qed.

 
Theorem getter_cache_key input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock t ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->read_indexes s bs tx ->
storage_key_order bs tx ->has_word s(strlit "addr")target ->lookup_key s bs tx target ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache t tx buf /\read_indexes t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache u tx buf /\read_indexes u bs tx).
change(R t).
refine(returning_account_frame_k input ctxt s0 k(function_body guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru & Cu & Iu);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(linked_cache_state_frame u v _ _ E Cu)|exact(read_indexes_state_frame u v _ _ E Iu)]].
- intros u(Ru & _ & _).
pose proof Ru as(hp & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru & Cu & Iu)HF.
pose proof Ru as(h0 & old & fresh & warm & H0 & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold heap_ptr_at in H0,Hb;rewrite Hb in H0;injection H0 as <-.
split;[exact(runtime_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+ exact(linked_cache_older_words u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+ exact(read_indexes_block_words u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach Eq AddrP(Re & Ce & Ie)OptRun.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
destruct Mode as[(High & Fit)|(A & B)].
2:{ exact(scoped_optional_heap input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce
(heap_account_read_frame true s en tx target Eq A)(heap_block_read_frame s en bs target Eq B)Order(AddrP target Addr)OptRun). }
exact(scoped_optional_high input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End Qa27.

Module QcSK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QLQ QY Qh6 QT QU QZ QQ QbL QkB Qbh QaH QN Qam Qar Qke QaJ Qad Qgo Qbe Qxt QaS Qd4.
Import Quz Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qa3 Qarg QaHo.

Definition paid_read_slot {F}(s:state 64 F)bs tx tab:Prop:=
gas_cell s bs 72=Word tab \/gas_cell s tx 8=Word tab \/gas_cell s tx 40=Word tab.

Lemma paid_read_fields {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->remaining_links s tx ->paid_read_slot s bs tx tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32 /\
(forall a,scratchStart<=w2n a ->memory t a=memory s a) /\
transaction_fields_after_record t tx /\remaining_links t tx.
Proof.
intros Tables Order (St & Cr) Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Pick:exists r,List.In r((old++fresh)++warm) /\table_address r=tab /\
(List.In r old \/exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\
gas_cell s tx(record_offset spec)=Word(table_address r))).
{ destruct Field as[B|T0].
- destruct(row_binding_member s bs (block_rows++[account_index_table]) old account_index_table Block
ltac:(apply in_or_app;right;cbn;auto))as(p & r & z & Eq & ((_ & Sc) & _)).
assert(In:List.In r old)by(rewrite Eq;apply in_elt).
exists r;split;[apply in_or_app;left;apply in_or_app;auto|].
change(gas_cell s bs 72=Word(table_address r))in Sc;split;[congruence|auto].
- assert(Spec:exists spec,List.In spec tx_rows /\(record_offset spec=8 \/record_offset spec=40) /\gas_cell s tx(record_offset spec)=Word tab).
{ destruct T0 as[A|A];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];cbn[tx_rows List.In record_offset];auto 10. }
destruct Spec as(spec & I & Off & Cell).
destruct(row_binding_member s tx tx_rows fresh spec Tx I)as(p & r & z & Eq & ((_ & Sc) & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|].
split;[congruence|right;exists spec;auto]. }
destruct Pick as(r & Ir & <- & Place).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L & Le & End).
unfold gas_cell;apply(W _ _ _ L Le End (proj1(apart_as_segments _ _)Away _ _ Own)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(reusable_set_high s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(transaction_field_floor_frame s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->(record_offset spec=24 \/record_offset spec=56) ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Member Offset (cap & q & P & Slot & Row).
unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)as(p & actual & z & Eq & ((_ & Sc) & _ & _)).
assert(InFresh:List.In actual fresh)by(rewrite Eq;apply in_elt).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));congruence).
subst actual.
assert(Apart:apart_from(instance_segments q)r).
{ destruct Place as[Old|(tag & Tag & Off & FieldR)].
- apply(proj2 Group r q Ir Iq);intro Same.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND.
apply(nodup_app_disjoint _ _ (table_address r) ND);[apply in_map;exact Old|rewrite Same;apply in_map;exact InFresh].
- refine(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first hp tag spec r q
Tables H Tag Member _ FieldR Ready Slot (proj1 Row)).
intros ->;lia. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)Apart b len Seg)C).
}
split;[refine(Keep _ _ _ St)|refine(Keep _ _ _ Cr)];cbn[tx_rows List.In record_offset];auto 10.
Qed.
End QcSK.

Module Qa4n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdu Qaw Qfy Qbl QaA QlA QT QQQ QU Qba Qavw QcS Qbg QFS QaE Qsl QQ Qcz Qat Qxu QJI Qab Qbp Qag QTH QPQ QaH QaQ QN Qaz QaJ Qad Qao QaS Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Import Qar QcSK QLQ QY QZ QPJ QX7 QRa Qgo Qxt.

Definition paid_fields {F}(x y:state 64 F)tx msg:Prop:=
gas_cell y msg 32=gas_cell x msg 32 /\transaction_fields_after_record y tx /\remaining_links y tx.

Lemma paid_fields_data {F}(x y z:state 64 F)tx msg:
paid_fields x y tx msg ->memory_globals z=memory_globals y ->memaddrs z=memaddrs y ->be z=be y ->
paid_fields x z tx msg.
Proof.
intros(E & Order & St & Cr) Data D B.
pose proof(f_equal fst Data:memory z=memory y)as W.
split;[unfold gas_cell;rewrite W;exact E|split].
- unfold transaction_fields_after_record,gas_cell;rewrite W;exact Order.
- split;[eapply linked_transaction_field_data;[| | |exact St]|eapply linked_transaction_field_data;[| | |exact Cr]];assumption.
Qed.

Theorem get_code_paid {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
transaction_fields_after_record s tx ->remaining_links s tx ->paid_fields s t tx msg.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Order Links.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(paid_fields_data s s t tx msg (conj eq_refl(conj Order Links)) Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ Prefix Before De Be)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(runtime_tables_data en entry _ _ _ _ _ _ _ _ _ _ _ _ Pre eq_refl eq_refl eq_refl)as Re.
destruct(evaluate_invariants _ _ _ _ Make)as(Dz & _ & Bz & _).
pose proof(runtime_storage_key_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ Re Lo Floor Gz Dz Bz Around)as Ck.
destruct(paid_fields_data s s entry tx msg (conj eq_refl(conj Order Links)) Before De Be)as(MsgE & Oe & St & Cr).
assert(He:heap_ptr_at entry hp)by(unfold heap_ptr_at;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Ptr).
assert(Hz:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite Gz;exact He).
destruct(old_owned_region_keeps_transaction_fields entry z bs pl rows n bo arr tx log builder msg fence first
hp hp buf 64 Re He Hz (N.le_refl _) (or_introl(active_key_region _ _ _ _ _ _ _ _ _)) Floor Dz Bz
ltac:(intros a _ Out;apply Around;lia))as(Cells & Transfer).
assert(Z:paid_fields s z tx msg).
{ split;[unfold gas_cell;rewrite Around;[exact MsgE|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|split].
- apply(transaction_field_floor_frame entry z tx Oe);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10. }
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h & item & P & Slot & Row & Size & Older).
pose proof(runtime_tables_data z u _ _ _ _ _ _ _ _ _ _ _ _ Ck eq_refl eq_refl eq_refl)as Ru.
pose proof Ru as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(returning_mark_read u mid 40 "k" tx _ buf (proj1 Mu) Ts Slot Key Write)as(e & f & v & T & K & V & E & Call & Fm).
assert(Me0:mapped e)by(unfold mapped;rewrite(f_equal code E:code e=code u),(f_equal memaddrs E:memaddrs e=memaddrs u);exact Mu).
pose proof(runtime_tables_data u e _ _ _ _ _ _ _ _ _ _ _ _ Ru
(f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E))as R0.
destruct(paid_fields_data s z e tx msg Z (f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E))as(M0 & O0 & L0).
assert(Slot0:paid_read_slot e bs tx (table_address item)).
{ right;right;unfold gas_cell;rewrite(f_equal memory E:memory e=memory u);exact(proj2 Slot). }
destruct(paid_read_fields e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 O0 L0 Slot0 Me0 T K V Call)as(W & _ & Rest).
pose proof(paid_fields_data s f mid tx msg (conj(eq_trans W M0)Rest)
(f_equal (@memory_globals F)Fm)(f_equal (@memaddrs 64 _)Fm)(f_equal (@be 64 _)Fm))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(paid_fields_data s mid t tx msg Imid All D B).
Qed.
End Qa4n.

Module Qa5I.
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
Import Qdu Qaw QbiF QaPS Qas QY QT QU QnR QZ QQ Qp3 Qg2 Qac QaH QN Qam QaJ Qad QsN.
Import Qbh Qag Qa4n QcSK QLQ Qa3 Qj3 QaH0 QbL Qar Qbe Qxt Qgo QaS Qd4 Qb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(message_table_regions bs pl rows n bo arr tx log builder fence first).


Definition paid_effect (s t:state 64 F):Prop:=
RM t /\(transaction_fields_after_record s tx ->remaining_links s tx ->paid_fields s t tx msg).

Lemma paid_trans (s u t:state 64 F):paid_effect s u ->paid_effect u t ->paid_effect s t.
Proof.
intros(_ & A)(T & B);split;[exact T|intros O L].
destruct(A O L)as(W & Ou & Lu);destruct(B Ou Lu)as(V & Rest);exact(conj(eq_trans V W)Rest).
Qed.

Lemma paid_frame (s t:state 64 F):RM s ->state_frame t=state_frame s ->paid_effect s t.
Proof.
intros R E;split;[exact(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros O L;exact(paid_fields_data s s t tx msg(conj eq_refl(conj O L))
(f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)).
Qed.

Lemma paid_heap_words (s t:state 64 F) hp:RM s ->RM t ->heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->paid_effect s t.
Proof.
intros R T H D B Keep;split;[exact T|intros Order (St & Cr)].
destruct R as(q & old & fresh & warm & P & _ & _ & A & C & E & G & J & _ & _ & _ & Tx & _ & Group & _).
pose proof(heap_fold s hp q H P)as Eq;subst q.
destruct T as(stop & os & fs & ws & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tt & _ & Gt & _).
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
split;[apply(transaction_field_floor_frame s t tx Order);intros spec I;exact(Cells _ (Fit spec I))|].
assert(Transfer:forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec I (h & r & Ph & Slot & Tr).
pose proof(heap_fold s hp h H Ph)as Eq;subst h.
assert(SlotT:gas_cell t tx(record_offset spec)=Word(table_address r))by(now rewrite Cells by exact(Fit spec I)).
exists stop,r;split;[exact Pt|split;[exact SlotT|]].
assert(Mid:truncate_row t hp r).
{ apply(truncate_row_segments s t hp r Tr D B).
destruct(row_binding_member s tx tx_rows fresh spec Tx I)as(pre & item & post & Eq & ((_ & S0) & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(reusable_address_unique s hp hp item r(proj1(proj1 Group item In))(proj1 Tr));congruence).
subst item;intros b len a Seg Cell.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len Group In Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia. }
destruct(row_binding_member t tx tx_rows fs spec Tt I)as(pre & item & post & Eq & ((_ & S0) & _)).
assert(In:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(reusable_address_unique t stop hp item r(proj1(proj1 Gt item In))(proj1 Mid));congruence).
subst item;exact(conj(proj1(proj1 Gt r In))(proj2 Mid)). }
split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.

Lemma paid_set (s t e f:state 64 F) tab key rv:
RM s ->RM t ->mapped s ->state_frame e=state_frame s ->state_frame t=state_frame f ->
paid_read_slot s bs tx tab ->has_word e(strlit "t")tab ->has_word e(strlit "key")key ->
has_word e(strlit "value")(n2w 1) ->evaluate(function_body guestFn_htab_set,e)=(Some(panSem.Return rv),f) ->
paid_effect s t.
Proof.
intros R T M E Z Slot Tab K V Run;split;[exact T|intros O L].
destruct(paid_frame s e R E)as(Re & A);destruct(A O L)as(W & Oe & Le).
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite E;exact M).
assert(SlotE:paid_read_slot e bs tx tab)by(change(paid_read_slot(state_frame e)bs tx tab);rewrite E;exact Slot).
destruct(paid_read_fields e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Re Oe Le SlotE Me Tab K V Run)as(U & _ & Rest).
exact(paid_fields_data s f t tx msg(conj(eq_trans U W)Rest)
(f_equal (@memory_globals F)Z)(f_equal (@memaddrs 64 F)Z)(f_equal (@be 64 F)Z)).
Qed.
Lemma paid_mark phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
paid_effect s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
split;[|exact K].
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx & _).
destruct(row_binding_member s tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item)key (proj1 M) TG Slot A Run)
as(en & fin & ret & Tab & Key & V & Entry & Body & Exit).
exact(paid_set s t en fin _ _ _ R T M Entry Exit (or_intror(or_introl(proj2 Slot))) Tab Key V Body).
Qed.

Lemma paid_block_mark (s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
paid_effect s t.
Proof.
intros R T M Run.
pose proof R as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)as(pre & item & post & Parts & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & Tab & K & V & Body).
exact(paid_set s t en fin _ _ _ R T M Entry Exit (or_introl(proj2 Slot)) Tab K V Body).
Qed.
End Effects.
End Qa5I.

Module Qb4a.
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
Import Qdu QaA Qa5I Qb7 Qas QLv Qgn QGz Qhy Qac.
Import QkH Qa8j Qa4n QLQ Qgo QT QU Qap QpJ Qak QaE QGZ QQ QcP Qtl Qp3 QTk Qab Qai QJ Qaa Qbh QaH QFw QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@paid_effect F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@paid_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@paid_trans F bs pl rows n bo arr tx log builder msg fence first).

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma paid_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(paid_block_mark bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma paid_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(paid_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(paid_mark bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(paid_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.
Theorem account_paid_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
paid_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(paid_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(paid_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(paid_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(paid_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.
End Qb4a.

Module QaY9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qbl QanF QKV QVW QMj Q5O QaoB QyP QT QaW QmG QfD QdR Qaq Qb5 Qlo QbC QqL Qzn QQ QmN QeT Qea Qgc Qab Qan QJ Qbt Qag QbE QjC QmK QN Qxl Qqd Qao.
Import QY Qs5 QgD Qcq Qay QiK QZ.
Import QmO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).

Lemma setup_stack stmt (e:state 64 F) site f args:
mapped e ->(f=strlit "charge_gas" \/f=strlit "stack_pop") ->calls_here site f args ->
preserves_invocation stmt e Q site f args.
Proof.
intros M Kind Here x p ls rt r z At ((Reg & Cell) & Px) Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Cell)))as Ev.
assert(Check:stack_effect f=true)by(destruct Kind as[->| ->];reflexivity).
assert(Heap:operand_heap x z).
{ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct Kind as[->| ->].
- split;[|exact(conj D(conj B(catalog_slot_older_words x z (strlit "charge_gas") args p ls rt ev r eq_refl Mx Ev Fr Enter Run)))].
destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
apply fmap_eq_flookup;intro k;exact(preserves_key_sound k 5 (strlit "charge_gas") ltac:(vm_compute;reflexivity)
vs p ls rt Look (set_locals ls(dec_clock x)) z r(proj1 Mx) Run).
- destruct(operand_words x ev (strlit "stack_pop") args 1 p ls rt r z eq_refl Mx Fr Ev Enter Run Flow)as(G & W).
refine(conj G(conj D(conj B _)));intros q Low;apply W;split.
+ apply scratch_frame_slot_disjoint;[exact Fr|lia|lia].
+ pose proof(proj1 Fr)as L;change(scratchStart<=w2n ev)in L;lia. }
assert(Plain:setup_plain x z ev).
{ split;[exact Heap|split].
2:{ destruct Kind as[->| ->].
- exact(slot_above_frame x z (strlit "charge_gas") args p ls rt ev r eq_refl Mx Ev Enter Run).
- destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx) Fn Found)as ->.
exact(pop_above_frame (set_locals ls(dec_clock x)) z ev r Mx Ev Fr Run Flow). }
intros i I.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall j,j<280 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Cls:kept_class ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ba:bank_apart x ev(ev+n2w i)%w).
{ pose proof(proj1(proj1 Cell))as(_ & _ & _ & b & sp & cap & fp & top & B & _ & C & _ & _ & _ & Fit & _).
intros base c Hb Hc;rewrite B in Hb;rewrite C in Hc;injection Hb as <-;injection Hc as <-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(packet_stack_writer stmt e ev rec (ev+n2w i)%w (gas_cell x ev i) M Fr Gap Cls site f args Check Here x p ls rt r z At (conj(proj1 Cell)(conj Ba eq_refl))Enter Run Flow))). }
exact(conj(conj(regions_operand o x z _ _ _ _ _ Heap Reg)
(packet_stack_writer stmt e ev rec a _ M Fr Gap (proj1 Clear) site f args Check Here x p ls rt r z At Cell Enter Run Flow))
(Move x z Plain Px)).
Qed.

Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).
Theorem checked_setup_special (e y:state 64 F) stmt bnd extra special r:
checked_extra_effects special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Live site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z) ->
preserves_phrase stmt e Live q) ->
Live e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B (((Reg & Cell) & Px) & Bf & Ga).
assert(H:operand_heap x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(regions_operand o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold above_active_frame;intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Live T _(checked_function_invocation _ _ Live T bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_ & Sx & _) & Px) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Live f Rd T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
2:{ exact(Writers site f args(or_intror Ext)Here x p ls rt r0 z At Ix Enter Body Fl). }
clear B;rename Base into B.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
* exact(setup_stack _ e site f args M (or_introl Chg) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
* exact(setup_stack _ e site f args M (or_intror Pop) Here x p ls rt r0 z At (proj1 Ix) Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site f args ltac:(tauto) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in *.
destruct(setup_mask o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx
(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(W & Step).
exact(conj W(Move x z Step Px)).
+ exact(Writers site f args (or_introl Wr) Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct(launch_store q)eqn:Store.
2:{ exact(Special q Sp Store T x r0 z At Ix Body Fl). }
clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W & Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(light_launch_store_keep x z x ev rec _ _ r0 Sp Fr Gap
(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.

Theorem checked_setup_watch (e y:state 64 F) stmt bnd extra r:
checked_extra_effects launch_store(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Live site f args) ->
Live e ->evaluate(stmt,e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Check Class M Writers.
refine(checked_setup_special e y stmt bnd extra launch_store r Check Class M Writers _).
intros q Yes No;congruence.
Qed.

Theorem setup_prefix_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Live site f args) ->
Live e ->evaluate(started_prefix(function_body f0),e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Kind M Writers.
refine(checked_setup_watch e y _ launch_bnd (fun _=>false) r _ (fun f B=>or_introl B) M _).
- destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)].
- intros site f args[W|Bad] Here;[exact(Writers site f args W Here)|discriminate].
Qed.
End Prefix.
End QaY9.

Module QbeX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKV QaoB QaY9 QCJ QyP QT QfD QZ Qaq Qb5 Qbu Qcq QTM QPL QbC QqL Qao7 QQ QmN Qea Qab Q6K Qan Qbt QN Qao Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.



Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).
Context (P:state 64 F->Prop)(Move:forall x y,setup_plain x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x /\P x).


Local Abbreviation Live:=(fun x=>Q x /\placed_frame_buffer x ev /\guest_arenas x).

Lemma setup_state_charge stmt (e:state 64 F) site args:
mapped e ->calls_here site(strlit "charge_state_gas")args ->
preserves_invocation stmt e Live site(strlit "charge_state_gas")args.
Proof.
intros M Here x p ls rt r z At Ix En Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((Reg & Cell) & Px) & Bf & Ga).
pose proof(proj1(proj1(proj1 Cell)))as Ev.
pose proof(charge_inv_light stmt e x ev rec site args M Fr Gap Here x p ls rt r z At
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga)) En Run Flow)as(_ & Buf).
split;[|exact Buf].
pose proof En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)QTM.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & W).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r (proj1 Mx) Ev A K W charge_cw Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
enough(Watch z /\setup_plain x z ev)as(Wz & Step)by exact(conj Wz(Move x z Step Px)).
refine(setup_local o bs tx msg fence first ev rec a Fr Gap x z
(charge_globals(set_locals ls(dec_clock x))z r(proj1 Mx)Run) D B _ _ (conj Reg Cell)).
- pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros q H;apply Keep;intros i I E;subst q.
destruct H as[L|[L|(j & J & Eq)]].
+ rewrite Off in L by(cbn in I;intuition lia);lia.
+ rewrite Off in L by(cbn in I;intuition lia);cbn in I;intuition lia.
+ apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
- apply Keep;intros i I;apply(proj1 Hand);cbn in I|-*;tauto.
Qed.

Definition funds_extra (f:mlstring):=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas").
Theorem funds_prefix_watch (e y:state 64 F) f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e Live site f args) ->
Live e ->evaluate(before_mark funds_mark(function_body f0),e)=(r,y) ->launch_flow r ->Live y.
Proof.
intros Kind M Writers.
assert(Check:exists bnd, checked_extra_effects launch_store(effect_function bnd 5)(before_mark funds_mark(function_body f0))=true /\
forall f,bnd f=true ->call_bnd f=true).
{ destruct Kind as[->| ->].
- exists call_bnd;split;[exact call_prefix_checked|auto].
- exists cc_bnd;split;[exact cc_prefix_checked|intros f B;unfold call_bnd;rewrite B;reflexivity]. }
destruct Check as(bnd & Check & Inc).
refine(checked_setup_watch o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ bnd funds_extra r Check _ M _).
- intros f B;apply Inc in B;unfold call_bnd,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args[Wr|Ext] Here;[exact(Writers site f args(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+ exact(Writers site f args(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+ exact(Writers site f args(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+ apply bool_decide_spec in C;subst f;exact(setup_state_charge _ e site args M Here).
Qed.
End Prefix.
End QbeX.

Module Qamj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QMj QXT QI1 QfD Qh3 Qiy QZ Qih Qlo QcQ QbO Qpg Qro QN Qqd Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.


Lemma packet_scratch_shape {F}(a:state 64 F) root stack ev rec tail l hp:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
heap_ptr_at a hp ->w2n hp<=scratchStart ->
forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->
kept_class ev rec x /\handler_outside ev rec x /\operand_untouched ev x /\
w2n rec<=w2n x /\cellP a ev rec x(memory a x).
Proof.
intros N Live Hp LimitHp.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Ps as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
intros x A High.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X];[lia|].
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
refine(conj Cls(conj Hd(conj _ (conj _ (conj Sx(conj(Ba x Bm)eq_refl)))))).
- split.
+ exact(proj2 Cls 16 ltac:(cbn;tauto)).
+ destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
- destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
Qed.
End Qamj.

Module Qa5J.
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
Import QkE QY Qo5 QU Qrr QrT QZ Qaq Qaj Qo8 Qhj QJ Qac QN QaU Qlm QmY Qau.
Open Scope N_scope.
Import extra.
Import panLang.
Local Opaque evaluate guest_table.
Lemma rejected_guard {F}(s:state 64 F) msg w:
has_word s(strlit "msg")msg ->eval s(fst(fst depth_parts))=Some(ValWord w) ->
negb(bool_decide(w=n2w 0))=true ->
exists d,gas_cell s msg 128=panSem.Word d /\1024<=w2n d.
Proof.
intros M E N0.
assert(Nz:w<>n2w 0)by(intros ->;discriminate N0).
change(eval s (Cmp Lower (Const(n2w 1024))(Op Add [depth_field(strlit "msg"); Const(n2w 1)]))=Some(ValWord w))in E.
destruct(Qo8.lower_true _ _ _ _ E Nz)as(a & b & [= <-] & R & Lt).
change(1024<w2n b)in Lt.
cbn[eval OPT_MMAP]in R.
destruct(eval s(depth_field(strlit "msg")))as[[[d]| |]|]eqn:Read;try discriminate R.
exists d;split;[exact(read_cell_word _ _ _ _ (QU.increment_eval s _ _ _ M)Read)|].
change(Some(ValWord(d+(n2w 1+n2w 0))%w)=Some(ValWord b))in R.
injection R as <-;rewrite(proj1 WORD_ADD_0)in Lt.
destruct(N.lt_ge_cases (w2n d) 1024)as[Small|Big];[|lia].
rewrite frame_slot_offset in Lt by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition rejected_depth {F}(s t:state 64 F) ev flag:=
flag=ValWord(n2w 0) /\exists u last msg d,reached begin_generic s reject_branch u /\
evaluate(reject_branch,u)=(Some(panSem.Return flag),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a) /\
gas_cell u ev 112=panSem.Word msg /\gas_cell u msg 128=panSem.Word d /\1024<=w2n d.

Theorem reject_depth {F}(s t:state 64 F) ev empty flag:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
rejected_depth s t ev flag.
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit clear_at_call eq_refl) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(v & last & V & Tail & End2).
destruct(Qhj.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(launch_returns_one _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(depth_test_returns_zero _ _ _ Guard)|].
unfold depth_test in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u (fst(fst depth_parts)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Key:has_word u(strlit "msg")msg)by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(rejected_guard u msg w Key Test On)as(d & ReadD & Limit).
assert(Ey:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
pose proof(read_cell_word _ _ _ _ (gas_address_eval y _ _ 112 Ey)V)as M.
exists u,last,msg,d;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G(conj Foot(conj M(conj ReadD Limit))))]].
Qed.
End Qa5J.

Module QaxN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVW Q5O QaA QanF QKV Qamj Qa5J QI1 QAJ QY QT QaW Qrr Qiy QdR QZ Qaq QaI QaC Qb5 Qih Qaj Qbg QFt QRx Qaby Qlo Qs5 QQ QcQ Qgc QnI Qpg Qab Qbz QJ Qac Qag Q7R QmK QN Qlm Qad Qa8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>copy_watch h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Away:forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w).

Lemma watch_refund (s t:state 64 F):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(forall i,List.In i refund_frame_fields ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->
W s -> W t.
Proof.
intros G D B Keep ((R & X & Apart & Old) & Path).
split.
2:{ refine(refund_trans initial s t Path(refund_memory s t(conj G(conj D(conj B _))))).
intros x Low;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia]. }
split.
- refine(regions_operand h s t _ _ _ _ _ (conj G(conj D(conj B _)))R).
intros x Low;apply Keep;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn[refund_frame_fields List.In]in I;intuition lia|lia].
- split;[exact(proj1(light_refund_keep s t s ev rec Fr Gap G Keep(conj X(fun _ _=>eq_refl))))|split].
+ assert(K:forall j,List.In j [8;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
intros b c L8 L232;rewrite K in L8,L232 by(cbn;auto);exact(Apart b c L8 L232).
+ rewrite(Keep a Away);exact Old.
Qed.

Lemma watch_store (s t:state 64 F) dst val:
slot_write refund_frame_fields dst val=true ->W s ->evaluate(panLang.Store dst val,s)=(None,t) ->W t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev ptr v Safe Ev A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(watch_refund s t(proj2(store_keeps_bindings _ _ _ _ Run))D B
(fun addr NotWritten=>proj2(proj2(stored_word _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.

Lemma watch_optional (s t:state 64 F):
mapped s ->W s ->evaluate(refund_if_charged,s)=(None,t) ->W t.
Proof.
intros M Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(watch_refund s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Free;apply Other;apply Free;cbn[refund_frame_fields List.In];auto 8.
Qed.

Lemma watch_move (s t:state 64 F):state_frame t=state_frame s ->W s ->W t.
Proof.
intros E (C & Path);exact(conj(watch_frame h s t _ _ _ _ _ _ _ _ E C)(refund_trans _ _ _ Path(refund_same _ _ E))).
Qed.

Theorem reject_watch (s t:state 64 F) flag:
mapped s ->W s ->rejected_depth s t ev flag ->W t.
Proof.
intros M W0 (_ & x & last & cm & depth & Site & Run & End & G & K & _).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:W x).
{ apply(watch_refund s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ Site)| |exact W0].
intros addr Safe;apply K;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto. }
refine(watch_move last t End _).
rewrite reject_refund_shape in Run.
destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & Final).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Final)as(w & Cond & Push).
pose proof(watch_store x u (gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(watch_store u v (gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A Mx))as Mv.
destruct(watch_optional v w Mv Wv Cond)as(Qw & Path).
split.
2:{ refine(refund_trans initial w last Path _).
exact(refund_stack _ w last ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr
(proj1(proj1(proj2 Qw))) Push Logic.I). }
exact(watch_stack reject_push_tail h w last ev rec 2 _ bs tx msg fence first a reject_push_effect
(mapped_preserved _ _ _ _ Cond Mv) Fr Gap Clear Push Logic.I Qw).
Qed.
Lemma reject_after_call (en mid post fin y:state 64 F) flag value:
mapped en ->W en ->rejected_depth en mid ev flag ->
state_frame post=state_frame mid ->mapped post ->
evaluate(QFt.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->W y.
Proof.
intros M Q Depth Fp Mp Tail Fy.
refine(watch_move fin y Fy _).
destruct(watch_move mid post Fp(reject_watch en mid flag M Q Depth))as(Qp & Path).
split.
2:{ refine(refund_trans initial post fin Path _).
exact(refund_stack _ post fin ev rec 1 _ started_tail_checked Mp Fr (proj1(proj1(proj2 Qp))) Tail Logic.I). }
exact(watch_stack _ h post fin ev rec 1 _ bs tx msg fence first a started_tail_checked Mp Fr Gap Clear Tail Logic.I
Qp).
Qed.
End Rejection.

Lemma reject_watch_seed {F}(s:state 64 F) root stack ev rec tail l hp a:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
owned_packet_cell s ev a ->scratchStart<=w2n a ->
copy_clear ev rec a /\(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) /\
cellP s ev rec a(memory s a).
Proof.
intros N Live Hp Limit Own High.
destruct(packet_scratch_shape s root stack ev rec tail l hp N Live Hp Limit a Own High)as(C & _ & O & R & P).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(active_cell_shape_hp s ev rec hp a(full_pair s ev rec(proj1(proj1(proj2 Live))))Fe Hp Own)as[X|X];[lia|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Apart:forall i,i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i I D E Eq;apply(f_equal(@w2n 64))in Eq;destruct X as[X|[->| ->]];rewrite !Off in Eq by lia;lia. }
split;[exact(conj C(conj O(conj R(conj(Apart 32 ltac:(lia)ltac:(lia)ltac:(lia))(Apart 40 ltac:(lia)ltac:(lia)ltac:(lia))))))|].
split;[|exact P];intros i I;apply Apart;cbn[refund_frame_fields List.In]in I;intuition lia.
Qed.

Definition rejection_tail {F}(pre y:state 64 F) ev:Prop:=
forall origin bs tx msg fence first rec a,frame_record ev ->w2n rec+104<=w2n ev ->
copy_clear ev rec a ->(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->
copy_watch origin pre bs tx msg fence first ev rec a ->copy_watch origin y bs tx msg fence first ev rec a /\refund_path pre y.

Lemma rejection_tail_sound {F}(h pre en mid post fin y:state 64 F) f ev flag value:
mapped h ->evaluate(started_prefix(function_body f),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
rejected_depth en mid ev flag ->state_frame post=state_frame mid ->mapped post ->
evaluate(QFt.after_started,post)=(Some(panSem.Return value),fin) ->
state_frame y=state_frame fin ->rejection_tail pre y ev.
Proof.
intros M Run Eq R Depth Fp Mp Tail Fy o bs tx msg fence first rec a Fr Gap Clear Away (Regions & Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(reject_after_call o pre bs tx msg fence first ev rec a Fr Gap Clear Away en mid post fin y flag value Me _ Depth Fp Mp Tail Fy).
assert(Heap:operand_heap pre en).
2:{ exact(conj(conj(regions_operand o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _ (eq_sym Eq) Cell))(refund_memory pre en Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity.
Qed.
End QaxN.

Module Qaur.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkM QKV Qas QpJ QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition setup_data (x:S):Prop:=
(forall L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition setup_live ev rec a (x:S):=
copy_watch s x bs tx msg fence first ev rec a /\setup_data x.
End Loss.
End Qaur.

Module QaTO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qku Qef QlA Qik Q1I QbnE QKV Qaur QFl QpA Qas QY Qah Qig QZ Qaq Qcq QEs QaE Qa4 QQ QqO Qxu Qan QJ QN QeH QG Qad Qao Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.




Lemma setup_expand (start x t o:state 64 HostMemory.HostMemory) ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec addr ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
setup_live o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x ->
root_driver_memory t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev /\
setup_live o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After (aa & ak & Linked) ((R & Sx & Bank & Cell) & Rows0 & Cache).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 \/ i=168 \/ i=176 ->gas_cell t ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split.
{ exists aa,ak;refine(linked_driver_heap_words x t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked K Dom Be _ _).
- intros loc Bound;apply Low;change(w2n heap_limit)with scratchStart;lia.
- intros;apply B;tauto. }
destruct Clear as(_ & _ & Rx & N32 & N40).
split.
2:{ split.
- intros items Input;pose proof(Rows0 items Input)as Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x t hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo items Rows _ _ Before After).
+ constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
* unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
* intros loc End;apply Low;exact(N.le_trans _ _ _ End Max).
+ intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed & Ok).
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body).
- intros ws item kb Input.
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x t K _ Dom Be _ (Cache ws item kb Input)).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (expand_body,u) (proj1 M) eq_refl _ _ Body).
+ intros loc Bound;apply Low;change(w2n heap_limit)with scratchStart;lia. }
split.
- refine(regions_compose o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(owning_heap_frame x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
End QaTO.

Module QbIk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QavV QT Qrd QU Qaq QQ QmN QW1 QEK Qauq Qab ReachKey Qan QJ QmK QN QwA QadB Qajw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Lemma setup_masked_argument {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->frame_record ev ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
forall site x args p ls rt,reached(started_prefix(function_body(launch_fn op)))e site x ->calls_here site(strlit "warm_address")args ->
wmark(masked_operand_name op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(chain_reach wcall wcx(masked_operand_name op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr (or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(wcall_here site _ args Here eq_refl))
as(z & Rz & Rs & Mz & Pz & Kz).
pose proof(proj2(rrk_sound(wmark(masked_operand_name op))(wax op)(wlf op)wal(masked_operand_name op)(setup_prefix op)z
(fun _=>True)(ev+n2w 240)%w (fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)
ltac:(unfold operand_invocation;intros;exact I)(warm_closed op Op)(setup_prefix op)(warm_check op Op)
z site x(proj1 Mz)(reached_root _ _)I(Kz(cut_scanned op Op))Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply wmark_shape in Mk;subst site;destruct Here as(_ & <-).
exact(warm_actual_operand x _ _ _ _ _ Mx Key Enter).
Qed.
End QbIk.

Module Qb4b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb6 Qjr QlS Qti QT Qk3 QU Qrr Qvn Qte QQ Qqr QeT Qat QrZ QagI Qab Qh7 QJ Qag Qa5 QN Qlm QYm Qqg Qay.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.

Lemma throw_launch_writes {F}(s t:state 64 F) (rec:word 64) err:
mapped s ->guest_arenas s ->child_arena s rec ->
evaluate(snd depth_parts,s)=(Some(Exception evm_tag err),t) ->
(forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a<scratchStart \/w2n rec<=w2n a ->memory t a=memory s a).
Proof.
intros M Ga Ar Run.
destruct(throwing_prefix_path _ _ _ Qvn.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ pose proof(read_only_sound _(@mark_readers_sound F)_ child_prefix_is_read_only s t _(proj1 M)Early)as Same.
split;intros;[now rewrite(f_equal snd Same:globals t=globals s)|now rewrite(f_equal fst Same:memory t=memory s)]. }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(read_only_sound _(@mark_readers_sound F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:memory_globals v=memory_globals s)by exact(eq_trans(eq_sym Data)Keep0).

assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Here);exact(proj1 M)).
unfold Qvn.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
assert(Avoid:@callee_avoids F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(child_entry_arguments x vs p ls rt Look)as(-> & _).
exact(evm_free_sound(function_body guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(finished_bind_to_frame true _ _ _ _(strlit "cm")One(strlit "child_message")binding_actuals launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(child_entry_arguments(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct Ar as(fp & sp & Fp & Sp & Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(child_message_globals(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m & -> & Lo & Hi & Gm).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region & Rlo & Rhi & Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:has_word site(strlit "cm")m)by(unfold site,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=guest_table)by(rewrite(reached_code _ _ _ _ Launch);exact(proj1 M)).
pose proof(launch_tail_throw site fin m err Cs Cm Tail)as Same.
pose proof(eq_trans Exit End)as SF.
assert(Final:memory_globals t=memory_globals mid)by(exact(eq_trans(f_equal (@memory_globals F) SF)Same)).
split.
- intros k Ne;cbn[set_locals dec_clock set_clock globals]in Gm;rewrite(f_equal snd Final:globals t=globals mid),Gm,Gv,FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[contradiction Ne;exact(eq_sym E)|reflexivity].
- destruct Ga as(hp & f & p & (_ & Fp0 & _) & (_ & _ & Low & _)).
rewrite Fp in Fp0;injection Fp0 as <-.
intros a A;rewrite(f_equal fst Final:memory t=memory mid),<-(f_equal fst MGv:memory v=memory s).
apply Outside;unfold outside_allocation;lia.
Qed.
End Qb4b.

Module QdlK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QanF QKV QVW Q5O QaxN QT Qrr QrT QbM Qaq Qaj Qbg QaK QRx Qaby Qlo QQ QeT QnI Qab QJ Qac Qag QmK QN Qlm Qaci.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.

Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>copy_watch h x bs tx msg fence first ev rec a /\refund_path initial x).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Away:forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w).


Lemma watch_reject_throw (s t:state 64 F) err:
mapped s ->W s ->evaluate(reject_branch,s)=(Some(Exception evm_tag err),t) ->W t.
Proof.
intros M Wx Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t err(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t err(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
pose proof(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away s u
(gas_addr(strlit "ev")64)(Op asm.Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(watch_store h initial bs tx msg fence first ev rec a Fr Gap Away u v
(gas_addr(strlit "ev")72)(Op asm.Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
destruct(watch_optional h initial bs tx msg fence first ev rec a Fr Gap Away v w Mv Wv Cond)as(Qw & Path).
split.
2:{ refine(refund_trans initial w t Path _).
exact(refund_stack _ w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr
(proj1(proj1(proj2 Qw))) Push eq_refl). }
exact(watch_stack reject_push_tail h w t ev rec 2 _ bs tx msg fence first a reject_push_effect
(mapped_preserved _ _ _ _ Cond Mv) Fr Gap Clear Push eq_refl Qw).
Qed.
End Rejection.

Lemma generic_throw_split_prefix {F}(h pre en mid t:state 64 F) f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
active_child en ev ->empty_word en ->
evaluate(begin_generic,en)=(Some(Exception evm_tag err),mid) ->
state_frame t=state_frame mid ->
rejection_tail pre t ev \/
(exists u last,globals u=globals en /\rejection_tail pre u ev /\reached begin_generic en (snd depth_parts) u /\
evaluate(snd depth_parts,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last).
Proof.
intros M Run Eq R Ev (empty & Empty) Throw Exit.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(throwing_call_before_message en mid ev empty err(proj1 Me)Ev Empty Throw)
as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ Me At)as Mu.
assert(Heap:operand_heap pre en).
{ split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity. }
assert(Head:rejection_tail pre u ev).
{ intros o bs tx msg fence first rec a Fr Gap Cls Away (Regions & Cell).
refine(watch_refund o pre bs tx msg fence first ev rec a Fr Gap Away en u Gl _ _ _ _).
- now rewrite(proj2 Me),(proj2 Mu).
- exact(Qbg.reached_byte_order _ _ _ _ At).
- intros addr Safe;apply Mem;intros i I;apply Safe;cbn[refund_frame_fields List.In]in *;tauto.
- exact(conj(conj(regions_operand o pre en _ _ _ _ _ Heap Regions)
(cellP_data pre en ev rec a _ (eq_sym Eq) Cell))(refund_memory pre en Heap)). }
destruct Cases as[->| ->].
- left;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a last t (eq_trans Exit End)
(watch_reject_throw o pre bs tx msg fence first ev rec a Fr Gap Cls Away u last err Mu
(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)Branch)).
- right;exists u,last;exact(conj Gl(conj Head(conj At(conj Branch(eq_trans Exit End))))).
Qed.
End QdlK.

Module QaXM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QlA Q5O QaxN Qb4b QdlK QY QT Qk3 QZ QbM QaK Qs5 QQ QeT Qxu Qab QJ Qac Qag QmK QN Qlm Qad Qay.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.

Theorem throw_generic_tail_prefix {F}(h pre en mid t:state 64 F) f prefix ev err:
mapped h ->evaluate(prefix,h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
active_child en ev ->empty_word en ->guest_arenas en ->
evaluate(begin_generic,en)=(Some(Exception evm_tag err),mid) ->
state_frame t=state_frame mid ->rejection_tail pre t ev.
Proof.
intros M Run Eq R Ev Empty Ga Throw Exit.
destruct(generic_throw_split_prefix h pre en mid t f prefix ev err M Run Eq R Ev Empty Throw Exit)
as[Done|(u & last & G & Head & At & Branch & End)];[exact Done|].
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M R) At)as Mu.
assert(Gu:guest_arenas u)by(unfold guest_arenas,arena_pointers in *;rewrite G;exact Ga).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg & Sx & Bank & Old) & Path).
assert(Ar:child_arena u rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
destruct(throw_launch_writes u last rec err Mu Gu Ar Branch)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom & _ & Be & _).
refine(watch_move o pre bs tx msg fence first ev rec a last t End _).
split.
2:{ refine(refund_trans pre u last Path(refund_scratch _ _ _ _ Branch Keys _));intros;apply Words;lia. }
split.
- refine(regions_compose o u last _ _ _ _ _ Reg _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(owning_heap_frame u last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by discriminate;exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;discriminate|apply Keys;discriminate|exact Dom|exact Be|].
intros loc Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- split;[exact(proj1(light_launch_throw_keep u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch))|split].
+ pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros base cap L8 L232;unfold gas_cell in L8,L232;rewrite Words in L8,L232 by(right;rewrite Off by lia;lia).
exact(Bank base cap L8 L232).
+ rewrite Words;[exact Old|right;exact(proj1(proj2(proj2 Cls)))].
Qed.

Lemma rejection_tail_same {F}(s:state 64 F) ev:rejection_tail s s ev.
Proof. intros o bs tx msg fence first rec a Fr Gap Cls Away Q;exact(conj Q(refund_same s s eq_refl)). Qed.

Theorem throw_generic_tail {F}(h pre en mid t:state 64 F) f ev err:
mapped h ->evaluate(started_prefix(function_body f),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f)h begin_generic en ->
active_child en ev ->empty_word en ->guest_arenas en ->
evaluate(begin_generic,en)=(Some(Exception evm_tag err),mid) ->
state_frame t=state_frame mid ->rejection_tail pre t ev.
Proof. exact(throw_generic_tail_prefix h pre en mid t f (started_prefix(function_body f)) ev err). Qed.
End QaXM.

Module Qawj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbW QiE QT Qah Qav Qax QagS Qcm QdT QaK Qak QQ Qai Qdv QgY QJ Qag QmK Q7S QN QG Qlm Qay.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.

Definition generic_marker(p:prog 64):=match p with
|Dec k _ (Var Global g) (Seq (Call _ f _) _) =>
bool_decide(k=strlit "empty") && bool_decide(g=strlit "evm_empty") && bool_decide(f=strlit "set_retdata")
|_=>false end.

Example generic_observer:generic_marker begin_generic=true.
Proof. reflexivity. Qed.
Example generic_closed:forallb(excluded_entry generic_marker arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_init:forallb(excluded_entry generic_marker init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition extra_pure f:=bool_decide(f=strlit "frame_mem_alloc" \/f=strlit "trap_with").
Example extra_closed:forallb(Qah.entry_ok scratch_key extra_pure)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition launch_seed f:=extra_pure f || ext_scratch_seed f.
Lemma launch_seed_env {F} sp:@credit_env(scratch_value sp) F launch_seed.
Proof.
intros f Q;unfold launch_seed in Q;apply orb_true_iff in Q as[Pure|Ext];[|exact(ext_scratch_seed_env sp f Ext)].
intros vs pc ls sh L s t v M S E.
destruct(FLOOKUP guest_table f)as[[args [b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold scratch_value in *;rewrite(run_keeps_key _ _ extra_closed (_,set_locals ls s)(proj1 M)(lookup_guest_entry _ _ _ _ _ _ extra_closed Decl Pure) _ _ E);exact S.
Qed.

Definition launch_helpers:=ext_scratch_helpers++List.map strlit
["stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";"u256_is_zero";"sat_word";"add_sat";"ceil32";"words_of";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"extend_memory_cost2";"htab_has";"is_warm_address";"charge_gas";"warm_address";"ext_code_of";"is_valid_delegation";"calculate_delegation_cost";"calculate_message_call_gas";"frame_mem_alloc";"extend_memory"].
Definition launch_calls:=Eval vm_compute in fold_left add_arena_routine launch_helpers launch_seed.
Definition launch_ok f:=arena_check launch_calls(started_prefix(function_body f)) &&
keeps_key(strlit "ev")leaves_active(started_prefix(function_body f)).
Lemma launch_ok_both:launch_ok guestFn_op_staticcall=true /\launch_ok guestFn_op_delegatecall=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma generic_arenas input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start begin_generic en ->lower<=clock en ->guest_arenas en.
Proof.
intros D start U P R Time.
refine(paired_source_arena generic_marker start en begin_generic lower generic_closed generic_init
_ _ _ _ _ _ (declaration_base guestAst _ s0 D) U P generic_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
Qed.

Lemma prefix_room {F} f (h pre en:state 64 F) ev (rec:word 64):
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped h ->active_child h ev ->
(exists sp,FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
evaluate(started_prefix(function_body f),h)=(None,pre) ->memory_globals pre=memory_globals en ->
guest_arenas en ->
exists fp sp,active_child en ev /\FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n rec.
Proof.
intros K M Ev (sp & Sp & Side) E Data (hp & f1 & s1 & (_ & Fp1 & Sp1) & (_ & _ & _ & Bound & _)).
assert(Ok:launch_ok f=true)by(destruct K as[->| ->];apply launch_ok_both).
unfold launch_ok in Ok;apply andb_true_iff in Ok as(A & B).
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) launch_helpers launch_seed (launch_seed_env sp))as Env.
assert(Keep:scratch_value sp(globals pre))by exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ A h pre _ M Sp E Logic.I).
change(FLOOKUP(globals pre)(strlit "scratch_ptr")=Some(ValWord sp))in Keep.
rewrite(f_equal snd Data:globals pre=globals en),Sp1 in Keep;injection Keep as <-.
exists f1,s1;split;[|split;[exact Fp1|split;[exact Sp1|lia]]].
unfold active_child;rewrite<-(f_equal snd Data:globals pre=globals en).
exact(eq_trans(run_keeps_key _ _ (proj1 active_writer_table)(started_prefix(function_body f),h)(proj1 M) B _ _ E)Ev).
Qed.
End Qawj.

Module QcSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbC QaXM QaxN QWV QFt Qawj QapP Qa5J Qbqe QT QU QaT Qaq QaK Qjf QbS QaL QQ QcP QmN QbO Qab Qai QaN Qp6 Q3B QJ Qac Qag QmK QmC Qaa QN QG QaF Qlm QuH.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition quiet_loss (start s y:S) op (Fail:S->word 64->Prop):Prop:=
exists h f t,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f /\
(reached QG.entry_call start(function_body f)h /\reached frame_dispatch_call s(function_body f)h) /\
state_frame h=state_frame(dispatch_entry s(n2w op)) /\
((exists exn ev0,active_child s ev0 /\evaluate(function_body f,h)=(Some(Exception(strlit "EvmErr")exn),t) /\
((evaluate(started_prefix(function_body f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t ev0) \/
exists pre en mid,evaluate(started_prefix(function_body f),h)=(None,pre) /\memory_globals pre=memory_globals en /\
reached(function_body f)h begin_generic en /\quiet_generic_arguments en /\
evaluate(begin_generic,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\state_frame t=state_frame mid /\
rejection_tail pre t ev0 /\Fail pre ev0) /\
exists z u,state_frame z=state_frame t /\evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,u) /\state_frame y=state_frame u) \/
(exists value en mid flag,evaluate(function_body f,h)=(Some(panSem.Return value),t) /\
state_frame y=state_frame t /\reached(function_body f)h begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return flag),mid) /\quiet_generic_arguments en /\
(exists ev pre,active_child s ev /\active_child en ev /\rejected_depth en mid ev flag /\
evaluate(started_prefix(function_body f),h)=(None,pre) /\memory_globals pre=memory_globals en /\
rejection_tail pre y ev /\Fail pre ev))).

Lemma quiet_loss_dispatch input ctxt s0 k s u y op j ev rec lower (Fail:S->word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock u ->active_child s ev ->frame_record ev ->w2n (rec:word 64)+104<=w2n ev ->
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->
(op=244 \/op=250) ->reached QG.entry_call start frame_dispatch_call s ->mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
source_work statement_steps frame_dispatch_call s=Some j ->state_frame y=state_frame u ->
packet_loss_shape y ->(forall pre,rejection_tail pre y ev ->Fail pre ev) ->
(forall pre t z u exn,rejection_tail pre t ev ->mapped t ->state_frame z=state_frame t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(frame_error_call,z)=(None,u) ->state_frame y=state_frame u ->Fail pre ev) ->quiet_loss start s y op Fail.
Proof.
intros D start U P Time Ev Fr Gap Scratch Op Root M Fetch Call W End Bad Loss Caught.
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
assert(B:exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\function_body(opcode_decl op)=function_body f)
by(destruct Op as[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto).
destruct B as(f & Kind & Fb).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- destruct(call_handler_return _ s _ z op rv Op Cen Hop DL Run)as(h & t & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(reached_trans _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|right]]]].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))QFt.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(checked_call_post op0 _ h t value Op0 Args Cut Mh HRun)as(pre & en & mid & flag & post & fin & Prefix & Data & R & E & Q & One & Fp0 & Mp & Tail & Exit).
assert(F:state_frame y=state_frame t)by(rewrite End;exact HEnd).
exists value,en,mid,flag;split;[exact HRun|split;[exact F|split;[exact R|split;[exact E|split;[exact Q|]]]]].
pose proof(reached_trans _ _ _ _ _ _ AtH R)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold active_child;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch) Prefix Data Ga)as(fp & sp & A & Fp & Sp & Bound).
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
exists ev,pre;split;[exact Ev|split;[exact A|]].
assert(Depth:rejected_depth en mid ev flag).
2:{ split;[exact Depth|split;[exact Prefix|split;[exact Data|]]].
pose proof(rejection_tail_sound h pre en mid post fin y f ev flag value Mh Prefix Data R Depth Fp0 Mp Tail(eq_trans F Exit))as Rt;exact(conj Rt(Loss pre Rt)). }
apply(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E).
intro H;pose proof(One H)as Eq;rewrite H in E.
refine(push_no_packet_loss input ctxt s0 k en mid ev rec [] D ReachG
A Ga (ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Bound)))) (conj Fr(conj Gap _)) (or_introl Q) E (packet_loss_data y mid _ Bad)).
+ intros a I;inversion I.
+ exact(f_equal(@memory_globals _)(eq_trans F Eq)).
- destruct(call_handler_exception _ s _ z op exn Op Cen Hop DL Run)as(h & t & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(reached_trans _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|left]]]].
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
assert(Lost:forall pre,rejection_tail pre t ev ->Fail pre ev).
{ intros pre Rt;exact(Caught pre t (set_var(strlit "err")exn(set_locals(locals s)z)) u exn Rt
(mapped_preserved _ _ _ _ HRun Mh) HEnd eq_refl Handler End). }
exists exn,ev;split;[exact Ev|split;[exact HRun|split;[|exists z,u;exact(conj HEnd(conj Handler End))]]].
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0 & Op0 & Args).
assert(Cut:prefix_target started_mark [] (function_body f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f)))QFt.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(checked_throw op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre & en & mid & Prefix & Data & R & Q & E & F)].
+ left;exact(conj Early(Lost t(rejection_tail_same t ev))).
+ right;exists pre,en,mid;refine(conj Prefix(conj Data(conj R(conj Q(conj E(conj F _)))))).
pose proof(reached_trans _ _ _ _ _ _ AtH R)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold active_child;rewrite G;exact Ev)
ltac:(rewrite G;exact Scratch) Prefix Data Ga)as(fp & sp & A & _).
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
pose proof(throw_generic_tail h pre en mid t f ev exn Mh Prefix Data R A (ex_intro _ empty Empty) Ga E F)as Rt.
exact(conj Rt(Lost pre Rt)).
Qed.

 
Lemma quiet_loss_setup start s y op Fail:
quiet_loss start s y op Fail ->
exists h f ev pre r,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f /\
(reached QG.entry_call start(function_body f)h /\reached frame_dispatch_call s(function_body f)h) /\
state_frame h=state_frame(dispatch_entry s(n2w op)) /\active_child s ev /\
evaluate(started_prefix(function_body f),h)=(r,pre) /\launch_flow r /\Fail pre ev.
Proof.
intros(h & f & t & Kind & Fn & Hit & Eq & Cases).
destruct Cases as[(exn & ev & E & _ & [(Early & Bad)|(pre & en & mid & Prefix & _ & _ & _ & _ & _ & _ & Bad)] & _)|
(v & en & mid & flag & _ & _ & _ & _ & _ & ev & pre & E & _ & _ & Prefix & _ & _ & Bad)].
- exists h,f,ev,t,(Some(Exception(strlit "EvmErr")exn)).
exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Early(conj eq_refl Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
Qed.
End QcSL.

Module QaA9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QY Qyb QZ Qaq Qih QbO Qpg Qhf QN.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.


Import ListNotations.

Lemma packet_headers_preserved {F}(a out:state 64 F) ev rec:
frame_record ev ->full_packet a ev rec ->
(forall x,owned_packet_cell a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,packet_allocations out ev b len ->packet_allocations a ev b len.
Proof.
intros (Pf & Roof & _) Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab & keys & nodes & ord & max & size & stride & Name & _ & (O & NN & KK & T & Room) & (v & d & n & m & Slot & _ & Hv & Lv & _) & _).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply frame_slot_offset;lia).
intros b len [Del|(q & c & P & D & Z & Rest)].
- left;refine(relocated_back_five a out ev tab b len Name _ _ Del).
+ apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
+ intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;unfold gas_cell in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold gas_cell in Slot;rewrite Slot in P;injection P as <-.
assert(Header:forall i,List.In i [0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exists v,c;exact(conj Slot(conj D(conj Z Rest))).
Qed.
End QaA9.

Module QaB2.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import QlA QkM QKV QaUL QaA9 QhY QTN QaOj Q5O QaxN QrK Qas Qiy QpJ Qanl Qyb QZ Qaq QaK QaE Qlo QcQ QbO Qpg Qhf QaQ QN Qamj QfD QRx.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition quiet_prefix_ok:Prop:=
(forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
handler_outside ev rec a ->cellP s ev rec a(memory s a) ->copy_watch s pre bs tx msg fence first ev rec a) /\
(forall L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first).

Definition packet_tail_ok(t:state 64 F):Prop:=
forall rec a,frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->handler_outside ev rec a ->
copy_watch s pre bs tx msg fence first ev rec a ->
preserves_regions s t bs tx msg fence first /\memory t a=memory s a /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall ws item kb,cache_prefix pre ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma protected_log_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
packet_tail_ok t ->quiet_prefix_ok ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live)
((Res & Pack) & Clear & Capacity) Tail (Watch & Preserve & CacheStep).
pose proof(proj1(proj1 X))as(E & R & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
preserves_regions s t bs tx msg fence first /\memory t x=memory s x /\active_child t ev /\
(forall L,floored_rows pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\
(forall w q k,cache_prefix pre w q k bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi x Own High)as(_ & Hand & _).
exact(Tail rec x Fr Gap Cls Away Hand (Watch rec x Fr Gap Cls Hand Cell)). }
assert(Header:owned_packet_cell s ev (ev+n2w 88)%w).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer & _ & Et & Row & CacheEnd).
assert(Id:forall e,active_child t e ->e=ev).
{ intros e Ae;unfold active_child in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(packet_headers_preserved s t ev rec Fr Full (fun x A H=>proj1(proj2(Keep x A H))))as Stable.
pose proof(CacheEnd ws item kb (CacheStep ws item kb Prefix))as Ct.
split;[split|split].
4:{ exact(capacity_headers s t ev rec E Id Capacity Fr Full (fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:packet_allocations t ev data (8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,runtime_tables_owning s bs tx msg fence first owns /\owns data (8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec (or_introl eq_refl) _ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec (or_introl eq_refl) _ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(items & Rows & Apart).
refine(packet_from_rows t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(Row items (Preserve items Rows)).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z (Stable b len Alloc) Seg).
- intros e Ae (w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q (proj1 Ct) Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj (proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
Lemma reject_log_step start t root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
rejection_tail pre t ev ->quiet_prefix_ok ->
log_packet_head t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Live Head Tail.
refine(protected_log_step start t root stack rec tail l kb Before After N X C Live Head _).
intros r a Fr Gap Cls Away Hand Watch.
destruct(Tail s bs tx msg fence first r a Fr Gap Cls Away Watch)
as((Regions & ((Et & _) & _) & _ & Eq) & Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
- intro L;exact(refund_rows pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
- intros ws item key;exact(refund_cache pre t ws item key bs pl rows n bo arr tx log builder msg fence first Path).
Qed.
End Prefix.
End QaB2.

Module QczW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qbl QiK Qpu QVW QMj Qas QHO QT QU Qm6 QZ Qcq Qa4 QqL QV7 Qzn QXS QQ QYO QcQ QbMp QSj QjA Qab QhH Qiu QtG QdS QJ Qac Qag QjC QN QgD QCa Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Definition operand_cells {F}(s t:state 64 F)ev:=
forall a,operand_untouched ev a ->memory t a=memory s a.

Lemma bal_pop_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(binding_heap s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:operand_cells s z ev).
{ exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
split;[|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]].
2:{ exact(buffer_data_transfer s t ev (eq_trans (f_equal (@memory_globals _)Ft) Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_access_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:operand_cells s z ev).
{ refine(reader_invocation body start (fun u=>operand_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_mask_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(binding_heap s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:operand_cells s z ev).
{ exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QczW.

Module Qbz4.
Import asm.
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
Import QkH Qy0 Qpu Qas QT QU Qm6 QaY3 QaEo Qap Qak Qi5 QqL Qsl QQ QcP Qa6 QcQ QbO Qab Qai QJ QhL Qg2 Qaa QaPM QaH QN QpO QG Qaz Qao Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.



Theorem ext_high_record input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(rj_frame ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_high_k input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n heap_limit)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal (@memory 64 _) Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal (@memory 64 _) Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Qbz4.

Module QaVy.
Import asm.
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
Import QkH Qy0 QdZ Qpu QczW Qbz4 QMj QOh Qas Qel QY QT QU Qm6 Qpy Qrb QWp Qap QZ Qaq Qcj Qak Qmg Qi5 Qa4 Qlo QbC QqL QgM QQ QcP Qa6 QcQ QbO Qea Qab Qai QJ QhL Qg2 Qag Qaa QN QpO QG Qqd Qaz Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.




Lemma operand_cell_step {F}(s t:state 64 F)ev rec x v:
frame_record ev ->operand_untouched ev x ->cellP s ev rec x v ->executing_stack_words t ev rec ->
operand_cells s t ev ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _) A(_ & Bank & E) St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
assert(H:forall i,i=8 \/ i=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply W.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia|rewrite Off by lia;lia]. }
intros b c B C;rewrite H in B,C by auto;exact(Bank b c B C).
Qed.

Lemma high_cell_step {F}(s t:state 64 F)ev rec x v:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n x ->cellP s ev rec x v ->executing_stack_words t ev rec ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->cellP t ev rec x v.
Proof.
intros(_ & Roof & _) Gap A(_ & Bank & E) St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
intros b c B C;unfold gas_cell in B,C;rewrite W in B,C by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Bank b c B C).
Qed.

Theorem lookup_tail_cell (ext:bool) input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b x val0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->storage_key_order bs tx) ->
reached QG.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
kept_class ev rec x ->operand_untouched ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_cells _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(Done & (K & _) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (K1 & _) & _ & _ & R1 & F1)].
{ exact(operand_cell_step h t ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l1 t ev rec x val0 (f_equal (@memory_globals _) F1)).
pose proof(operand_cell_step h u1 ev rec x val0 Fr Unt Mh (proj1(proj1(proj1(proj2 B1)))) K1)as G1.
destruct(bal_mask_step_cells _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (K2 & _) & _ & A2 & _ & R2 & F2).
apply(cellP_data l2 l1 ev rec x val0 (f_equal (@memory_globals _) F2)).
pose proof(operand_cell_step u1 u2 ev rec x val0 Fr Unt G1 (proj1(proj1(proj1(proj2 B2)))) K2)as G2.
destruct(bal_access_step_cells _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(Done & (K & _) & _)|(u3 & l3 & c & S3 & M3 & B3 & (K3 & _) & _ & Loc3 & R3 & F3)].
{ exact(operand_cell_step u2 l2 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 Done)))) K). }
apply(cellP_data l3 l2 ev rec x val0 (f_equal (@memory_globals _) F3)).
pose proof(operand_cell_step u2 u3 ev rec x val0 Fr Unt G2 (proj1(proj1(proj1(proj2 B3)))) K3)as G3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(phrase_cell chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(phrase_cell chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(bal_warm_above u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(high_cell_step u4 u5 ev rec x val0 Fr Gap Rx G4 (proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n heap_limit)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(bal_warm_cache u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(block_key_address bs)M4
(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(rj_ext_code_of input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(ext_high_record input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(linked_cache_state_frame u5 en _ _ eq_refl Cache5)(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(phrase_cell T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
- destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0 (f_equal (@memory_globals _)Ft)).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Z:cellP z ev rec x val0).
{ apply(high_cell_step en z ev rec x val0 Fr Gap Rx (cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(get_account_high_k input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(phrase_cell T u6 last ev rec 3 r x val0 Ct (path_mapped _ _ _ _ Ms Next) Fr Gap Cls G6 Tail Lf).
Qed.
End QaVy.

Module QbkW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QdZ Qbl QaVy QJb QQg QaFS QaDP Qbc3 QaQJ Qbbo QakA Qan3 QaLZ QT QaW Qh3 Qsj QsY Qaq QKU QkO Qa4 Qlo Qlr Qef QQ Qa6 QPs QeT QgK QeM Qan QJ QlY QN Qa7 Qqd Qaz Qbv Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.


Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma read_cell_high {F}(x z:state 64 F) ev rec a val0:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->cellP x ev rec a val0 ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall loc,w2n rec<=w2n loc ->memory z loc=memory x loc) ->cellP z ev rec a val0.
Proof.
intros Fr Gap High W Keys Words.
exact(high_cell_step x z ev rec a val0 Fr Gap High W
(executing_stack_high_keys x z ev rec Fr Gap Keys Words (proj1 W)) Words).
Qed.

Theorem sload_body_cell {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
kept_class ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->
cellP t ev rec watch(memory h watch).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good Class High Init.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(_ & _ & Sites).
set(P:=fun x:state 64 F=>cellP x ev rec watch(memory h watch)).
assert(Calls:forall site f args,sload_allowed f=true ->calls_here site f args ->
preserves_lexical_invocation (function_body guestFn_op_sload) h P site f args).
2:{ refine(checked_lexical_exit (function_body guestFn_op_sload) h P
(fun x y H _ _=>cellP_data x y ev rec watch _ H) sload_allowed Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached.
exact(packet_stack_writer _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(cellP_data x z ev rec watch _ D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(read_cell_high x z ev rec watch _ Fr Gap High W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(read_cell_high x z ev rec watch _ Fr Gap High W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) A)))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(read_cell_high x z ev rec watch _ Fr Gap High W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- intros loc Hloc;exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body loc (N.le_trans _ _ _ (executing_stack_floor x ev rec(proj1 W)) Hloc)).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites _ _ At))as H.
pose proof(QkO.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1 W)))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(read_cell_high x z ev rec watch _ Fr Gap High W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1 W))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1 W)) H) Body).
Qed.
End QbkW.

Module QdlL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaw QaA QlA QkF QRH Qaur QbkW QFl Qa9J QaOf Qas QY QT QQQ Qrd QU QOk Qh3 QdR Qaq QaE QQ Qg0 QJI Qbz Qac QqM QbE Q2b Qbx Quz QaQ QN Qar Qke QaJ Qc7 QhI Qad Qb2 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.

Import ListNotations.
Section Warm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (o:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(setup_live o bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma setup_warm_address (s t:S) ev rec a addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->mapped s ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s (load_table(memory s)ev 168) addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Live ev rec a s ->Live ev rec a t.
Proof.
intros Fr Gap Above M Setup RelKey Addr Run Before After ((R & Cell) & Rows0 & Cache).
pose proof Setup as(_ & _ & (Ev & _) & _ & r & b & Tables & (floor & Rows) & (A & B)).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)
as(hp & H & Al & Lim & Pa & Pb & Wa & Wb & Row & _).
assert(S168:gas_cell s ev 168=Word(table_address r))by(rewrite Pa;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address r))by(rewrite Pa,A;apply load_cell_word).
destruct RelKey as(start & Start & Rel).
rewrite <-Pa in Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & OrdEnd & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ft:state_frame t=state_frame fin)by exact(eq_trans EndFrame Inner).
pose proof(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
split;[split|split].
- refine(regions_compose o s t bs tx msg fence first R _).
intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(owning_state_frame fin t bs tx msg fence first O Ft).
exact(proj1(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv O BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first O eq_refl RO) (or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall)).
- pose proof(proj1(setter_layout_globals en fin hp rv Men H Al Lim SetCall))as Keys.
pose proof(executing_stack_floor s ev rec(proj1 Cell))as Low.
refine(read_cell_high s t ev rec a _ Fr Gap Above Cell _ _).
+ intros k I;rewrite(f_equal globals Ft:globals t=globals fin);apply Keys;cbn in I|-*;tauto.
+ intros loc Bound;rewrite(f_equal memory Ft:memory t=memory fin).
exact(reusable_set_high en fin hp r addr(n2w 1)rv (proj1 RowEn) H Lim Men eq_refl eq_refl eq_refl SetCall loc
ltac:(change(w2n heap_limit)with scratchStart;lia)).
- intros L0 I.
apply(rows_frame_step fin t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After Ft).
exact(warm_set_rows en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 r hp addr (n2w 1) rv Men After
(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After eq_refl (Rows0 L0 I))
(or_introl S152) RowEn H Rel eq_refl eq_refl eq_refl SetCall).
- intros ws item kb I.
refine(cache_frame_eq fin t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft _).
exact(cache_supported_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp addr(n2w 1)rv
(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl (Cache ws item kb I))
(or_introl eq_refl) S152 RowEn H Al Lim Rel M eq_refl eq_refl eq_refl SetCall).
Qed.
End Warm.
End QdlL.

Module QaH2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT QYD Qax QQ Qauq Qan QJ QmK QN QwA QadB Qajw.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Definition unexpected_warm op q :=
wcall q && negb(wmark(masked_operand_name op)q || wmark(strlit "code_address")q).

Lemma warm_sites_closed op:(op=244 \/op=250) ->
forallb(excluded_entry(unexpected_warm op)wcx)(functions guestAst)=true /\
excludes_site(unexpected_warm op)wcx(started_prefix(function_body(launch_fn op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Theorem remaining_warm_site {F} op(e x:state 64 F)site args:
(op=244 \/op=250) ->mapped e ->
reached(started_prefix(function_body(launch_fn op)))e site x ->calls_here site(strlit "warm_address")args ->
wmark(masked_operand_name op)site=false ->
site=delegated_warm /\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(warm_sites_closed op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as E.
unfold unexpected_warm in E;rewrite(wcall_here _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply wmark_shape in Hit;subst site;destruct Here as(_ & <-);split;reflexivity.
Qed.
End QaH2.

Module Q46.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QKV QbIk Qamj QcSL QaB2 Q5O QaxN Qaur QaTO QaoB QdlL QaY9 QrK QaH2 Qas QT Qk3 Qrd QU Qkz QYD QfD Qrb Qiy QZ Qaq Qb5 QcyU QaK Qjf Qcq QaE Qa4 Qlo Qs5 QwW Qef Qku QQ QcQ Qpg Qab Qan QJ Qac Qag QbE QmK Q2b QN QG QwA Qao QadB Q3V Qajw Qbst Qay.
Import QaT QbC.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition setup_linked ev x:=Data x /\root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev.
Definition setup_context ev rec a x:=(copy_watch s x bs tx msg fence first ev rec a /\setup_linked ev x) /\placed_frame_buffer x ev /\guest_arenas x.
Definition setup_key (en:S) ev:=exists addr,has_word en(strlit "addr")addr /\
warm_relative_key en(load_table(memory en)ev 168)addr.

Lemma setup_message (x en:S) ev rec:
state_frame en=state_frame x ->guest_arenas x ->executing_stack_words x ev rec ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E Ga Sx Root.
assert(Ar:child_arena x rec).
{ destruct Sx as((_ & _ & _ & b & sp & c & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & Low & Ord & _) &
(b1 & c1 & t1 & _ & _ & T1 & Tr & _) & _).
rewrite T in T1;injection T1 as <-;exists fp,top;auto. }
apply(message_setup_same x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)(f_equal memaddrs E)(f_equal be E)).
refine(conj Ga(conj Ar(conj(proj1 Sx)(conj _ Root)))).
destruct Root as(aa & ak & _ & _ & Links);exact Links.
Qed.

Lemma setup_masked_key (x:S) ev ls:
frame_record ev ->guest_arenas x ->
has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w ->
setup_key (set_locals ls(dec_clock x)) ev.
Proof.
intros(Floor & Roof & _)(hp & fp & top & (Hp & _) & _) Addr.
exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma setup_warm_call (x z:S) ev rec a args p ls rt r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
setup_context ev rec a x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->setup_context ev rec a z.
Proof.
intros M Fr Gap Clear Before After ((Watch & DataX & Root) & Bf & Ga) Enter Body Fl (addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(proj1(proj2 Watch))as Sx.
pose proof(setup_message x en ev rec eq_refl Ga Sx Root)as Setup.
assert(Supported:supported_warm_entry en ev)by(right;right;exists addr;auto).
destruct(warm_account_setup en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body)
as(Arena & _ & _ & _ & Linked).
assert(I:LiveAt ev rec a en).
{ split;[exact(watch_frame s x en _ _ _ _ _ _ _ _ eq_refl Watch)|].
destruct DataX as(R & C);split.
- intros L Input;exact(refund_rows x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (refund_same x en eq_refl)(R L Input)).
- intros w q k Input;exact(refund_cache x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (refund_same x en eq_refl)(C w q k Input)). }
destruct(setup_warm_address s bs pl rows n bo arr tx log buf address msg fence first lo en z ev rec a addr rv
Fr Gap (proj1(proj2(proj2 Clear))) M Setup Rel Arg Body Before After I)as(W & D).
refine(conj(conj W(conj D Linked))(conj _ Arena)).
exact(warm_account_buffer en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body Bf).
Qed.

Definition setup_failure (start d:S) op:Prop:=
exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
function_body(opcode_decl op)=function_body f0 /\
reached QG.entry_call start(function_body f0)h /\reached frame_dispatch_call d(function_body f0)h /\
state_frame h=state_frame s /\
active_child s ev /\frame_record ev /\w2n rec+104<=w2n ev /\
copy_clear ev rec a /\handler_outside ev rec a /\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") /\calls_here site f args /\
reached(started_prefix(function_body f0))h site x /\setup_context ev rec a x /\
QJ.entry_call x f args p ls rt /\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev) /\
(f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]) /\~setup_context ev rec a z.

Lemma quiet_setup_failure start d op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->state_frame d=state_frame s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
forall h f0 pre r,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
function_body(opcode_decl op)=function_body f0 ->
reached QG.entry_call start(function_body f0)h ->reached frame_dispatch_call d(function_body f0)h ->
state_frame h=state_frame s ->evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
~quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->
setup_failure start d op.
Proof.
intros Before After M0 Buffer Arena M D N X (ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
pose proof(proj1(proj1 X))as(Ev & _).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,setup_plain x z ev ->setup_linked ev x ->setup_linked ev z).
{ intros x z (Heap & Slots & _) (DataX & aa & ak & Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,frame_record ev ->w2n u+104<=w2n ev ->copy_clear ev u a ->
handler_outside ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(setup_context ev u a pre)as((Wa & Da & _) & _)by exact(conj Wa Da).
refine(setup_prefix_watch s bs tx msg fence first ev u a Fr Gap Cls Hand (setup_linked ev) Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J & Bf & Ga);split.
- destruct(setup_expand start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(light_extend start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~setup_key (set_locals ls(dec_clock x)) ev).
{ intros -> Key;apply Lost.
exact(setup_warm_call x z ev u a args p ls rt v (path_mapped _ _ _ _ Mh Visit) Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0);rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message s h ev rec H Arena (proj1 X) Init) site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct Enter as(vs & _ & Found & _).
destruct Fns as[->|Other].
- assert(Fw:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fw Found)as ->.
exact(warm_address_no_evm (set_locals ls(dec_clock x)) z ex(proj1 Mx)Body).
- rewrite(proj1 Mx)in Found.
exact(priced_callees_quiet _ Other vs p ls rt Found (set_locals ls(dec_clock x)) z ex(proj1 Mx)Body). }
exists f0,h,ev,u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(proj1 Prefix)as(hp & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:owned_packet_cell s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
left;exists tab;split;[exact Name|now left]. }
destruct(reject_watch_seed s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls & _ & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_ & Hand & _).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.

Lemma quiet_failure start d y op ev root stack rec tail l kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->state_frame d=state_frame s ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
quiet_loss start d y op(fun pre e=>~quiet_prefix_ok s pre e bs pl rows n bo arr tx log buf address msg fence first lo) ->
setup_failure start d op.
Proof.
intros Before After M0 Buffer Arena M D N X Layout Init Loss.
destruct(quiet_loss_setup _ _ _ _ _ Loss)as(h & f0 & e & pre & r & Kind & Fn & (Hit & LocalHit) & Entry & E & Run & Flow & Bad).
assert(H:state_frame h=state_frame s)by(rewrite Entry;exact D).
pose proof(proj1(proj1 X))as(Ev & _).
unfold active_child in E;rewrite(f_equal globals D:globals d=globals s)in E.
assert(e=ev)by(unfold active_child in Ev;rewrite Ev in E;now injection E);subst e.
exact(quiet_setup_failure start d op ev root stack rec tail l kb Before After M0 Buffer Arena M D N X Layout Init
h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad).
Qed.
End Loss.
End Q46.
