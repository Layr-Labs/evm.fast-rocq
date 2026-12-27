From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0004 ProofBatch0005 ProofBatch0022 ProofBatch0009 ProofBatch0026 ProofBatch0014 ProofBatch0019 ProofBatch0015 ProofBatch0024 ProofBatch0008 ProofBatch0011 ProofBatch0043 ProofBatch0042 ProofBatch0046 ProofBatch0001 ProofBatch0023 ProofBatch0018 ProofBatch0038 ProofBatch0034 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0033 ProofBatch0044 ProofBatch0012 ProofBatch0003 ProofBatch0007 ProofBatch0039 ProofBatch0016 ProofBatch0028 ProofBatch0035 ProofBatch0030 ProofBatch0029 ProofBatch0040 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0025 ProofBatch0032 ProofBatch0021 ProofBatch0041 ProofBatch0045.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.

Module QoP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgY Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSu QnC QaM.
Import QSC Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwI QbL Qcs.
Import Qbn Qaq.
Import Qcv Qyr QcL QhT Qaf Qeq Qc7 Qaa Qak Qai QbN QaS QeP Qih QeA Qac.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Lemma returning_child_path {F}(s t:state 64 F) p name args ps callee tail child:
code s=guest_table ->
prefix_target(child_binding name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP guest_table name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->
exists caller ls rt opened after last,
reached p s (DecCall(strlit "child")One name args tail)caller /\
QJ.entry_call caller name args callee ls rt /\
reached p s callee(set_locals ls(dec_clock caller)) /\
evaluate(callee,set_locals ls(dec_clock caller))=(Some(panSem.Return(ValWord child)),opened) /\
reached p s tail after /\state_frame after=state_frame opened /\has_word after(strlit "child")child /\
evaluate(tail,after)=(Some(panSem.Return(ValWord child)),last) /\memory t=memory last.
Proof.
intros C Prefix D Check Run;destruct(checked_prefix_path _ _ _ _ Prefix _ _ _ _ _ (reached_root p s) Run)
as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E) as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
pose proof(eq_trans(reached_code _ _ _ _ At) C)as Cb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb D L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child")tail Check after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
exists b,ls,sh,mid,after,last;split;[exact At|split;[exists vs;auto|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Ptr|split;[exact Exec|]]]]]]]].
pose proof(f_equal fst Data)as M;change(memory t=memory z)in M;rewrite M.
exact(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
Definition tail_preserves_marks {F}(start:state 64 F)lower tail:=
forall s t frame,
reached QG.entry_call start tail s ->has_word s(strlit "child")frame ->
captured_frame_packet s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->captured_frame_packet t frame.
Lemma captured_packet_memory {F}(s t:state 64 F) frame:
memory t=memory s ->captured_frame_packet s frame ->captured_frame_packet t frame.
Proof. intros M (sp & fp & X & Y & Bound & A & O);exists sp,fp;unfold gas_cell in *;rewrite M;auto. Qed.
Definition opened_tail_preserves_marks {F}(start:state 64 F)lower:=
forall s t frame,reached QG.entry_call start process_child_tail s ->has_word s(strlit "child")frame ->
opened_child_layout s frame ->captured_frame_packet s frame ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->captured_frame_packet t frame.
Theorem opened_process_returns_marks input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
opened_tail_preserves_marks start lower ->
forall s t frame,reached QG.entry_call start process_body s ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->captured_frame_packet t frame.
Proof.
intros D start Prior Saved ProcessTail.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
intros s t frame At Run Time.
destruct(returning_child_path s t _ _ _ _ _ _ frame (path_code _ _ C _ _ At)
process_open_site open_decl (proj2 child_return_checks) Run)
as(b & ls & rt & mid & after & last & Visit & Enter & Open & Body & Post & M & Ptr & Tail & Last).
pose proof(inner_exit_after_outer _ _ _ _ Open)as Before;rewrite Run,Body in Before;cbn [snd]in Before.
pose proof(inner_exit_after_outer _ _ _ _ Post)as After;rewrite Run,Tail in After;cbn [snd]in After.
destruct(opened_root_layout input ctxt s0 k b ls rt mid frame lower D Prior Saved
(reached_trans _ _ _ _ _ _ At Visit) Enter Body ltac:(lia))as(Packet & Layout).
apply(captured_packet_memory last t frame Last).
exact(ProcessTail after last frame (reached_trans _ _ _ _ _ _ At Post) Ptr
ltac:(change(opened_child_layout(state_frame after)frame);rewrite M;exact Layout)
(captured_packet_memory mid after frame (f_equal (@memory _ _) M) Packet) Tail ltac:(lia)).
Qed.
End QoP.

Module QdV.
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


Example system_entry_after_state_init:
forallb(cut_entry tail_marker system_body_marker safe_before_init)(functions guestAst)=true /\
before_cut tail_marker system_body_marker safe_before_init QG.entry_call=true /\
before_cut tail_marker system_body_marker safe_before_init(function_body guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem initialized_tail_storage_key {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start initialized_attempt_tail st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals st).
Proof.
intros M Base Site.
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(returned_initializer_key_floor start _ last v M Base E Run)as(buf & Key & Floor).
exists buf;auto.
Qed.



Import Qn1 QWY QsU QaS QcU Qbq Qac QoP.
End QdV.

Module Qcb.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import QaM3 QhY ProtectedGlobal Qah Qay Qce Qjr Qdx QaN QcK Qcl.
Definition nibble_key:=strlit "mpt_nib_scratch".
Definition nibble_first:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32)].
Definition nibble_suffix:=Seq mpt_hash_allocation(Seq mpt_key_allocation mpt_after_allocations).
Theorem initializer_nibble_range {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix nibble_first(Seq(allocate_global_bytes nibble_key 64)nibble_suffix),s)=(Some(panSem.Return ret),t))in E.
pose proof(returned_allocation_prefix nibble_first _ s t hp ret eq_refl C H Hi E) as First.
destruct(allocation_result nibble_first hp(globals s))as[buf gs].
destruct First as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence (allocate_global_bytes nibble_key 64) nibble_suffix u t ret eq_refl Tail)as(b & Alloc & Rest).
destruct(allocate_global_layout u b nibble_key 64 buf Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(nh:=heap_next buf(n2w 64))in *.
assert(Hb:heap_ptr_at b nh)by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu)as Cb.
destruct(returning_sequence mpt_hash_allocation _ b t ret eq_refl Rest)as(v & Hash & Next).
destruct(allocate_global_layout b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh & Vh & _ & Gv).
set(kh:=heap_next nh(n2w 40))in *.
assert(Hv:heap_ptr_at v kh)by(unfold heap_ptr_at;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Cb)as Cv.
destruct(returning_sequence mpt_key_allocation _ v t ret eq_refl Next)as(z & Key & End).
destruct(allocate_global_layout v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk & Zk & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End)).
exists buf;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
exists(heap_next kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qcb.

Module QeK.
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
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJY QaA3 QOo QaF QdG QanL QaIp Qhx.
Import QaYS.
Import Parameters SourceSemantics.
Import QdQ Qhm QQ Qq0 QtE Qd0 Qli QkS QTr QaB Qgu QrA QcG QaM QaZ.
Import QaO Qa9T QZ.
Import QaVi QbbB Qa9U QtW Qaf7 Qf4 Q4O.
Import Qbl0.
Import QY QJI Qci QJ QanL.
Import Qa2L.
Import alignment.
Import QbKa Qae Qad QaQA.
Import QbKb.
Import Q2r QbV Qax Qhn QjB QaN QdS QaW Qhm.
Import Qa2M.
Import QbKc QBt Qex Qbc Qay.
Import Qfl Qlf Qau Qa1 Qbdg QG.
Import QeG Qcp QaM Qag Qac Qcc.
Definition header_binding:=database_call_site(strlit "hdr").
End QeK.

Module Qdd.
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
Import QdV QaV QcC Qcb Qdi.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QeK QdA QaM QcI Qcc Qa2L Qcp Qfl Qew Qac Qag QeG Qjl Qd0 Qaf.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End Qdd.

Module QdZ.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.

Import Qwl Qdd QdF Qbb Qap Qab QcI QaN.
Example initialized_block_key_frame:keeps_key(strlit "bs")after_init_name block_state_fields=true.
Proof. vm_compute;reflexivity. Qed.
Theorem state_init_after_sponge {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n sponge_frontier<=w2n bs.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_record_permanent_floor start u block_creation M Base eq_refl Visit)as(bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[|exact Low];rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End QdZ.

Module QchD.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2 QbV.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QbU Qfa Qbv Qce.
Lemma journal_returns_storage_buffer {F}(s t:state 64 F)buf ret:
mapped s ->heap_ptr_at s buf ->w2n buf<=w2n heap_limit ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)sk_key=Some(ValWord buf).
Proof.
intros M H Hi E;change(evaluate(Seq sk_alloc after_key_alloc,s)=(Some(panSem.Return ret),t))in E.
destruct(returning_sequence sk_alloc after_key_alloc s t ret eq_refl E)as(mid & A & Tail).
destruct(allocate_global_layout s mid sk_key 64 buf (proj1 M) H Hi eq_refl A)as(_ & _ & _ & G).
rewrite(run_keeps_key _ _ sk_alloc_callees (after_key_alloc,mid) (proj1(mapped_preserved _ _ _ _ A M)) eq_refl _ _ Tail).
change(FLOOKUP(globals mid)sk_key=Some(ValWord buf));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem block_index_before_storage_key {F}(s t:state 64 F)base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_extra,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)sk_key=Some(ValWord buf) /\records_in_order t base hp buf [account_index_table].
Proof.
intros M G Hp Al Low Room Limit Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & W1 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & W2 & Last).
destruct(block_clear_effect s u base 56 G W1)as(G1 & _).
destruct(block_clear_effect u v base 64 ltac:(rewrite G1;exact G) W2)as(G2 & _).
destruct(record_sequence_prefix (strlit "bs")80 [account_index_table] journal_tail v t base hp ret (or_intror eq_refl) eq_refl
(mapped_preserved _ _ _ _ W2 (mapped_preserved _ _ _ _ W1 M)) ltac:(rewrite G2,G1;exact G)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hp) Al Low Room Limit Last)
as(mid & buf & (Ptr & Abuf & Bounds & Row & _) & Map & _ & Bind & Tail).
exists buf;split;[exact(journal_returns_storage_buffer mid t buf ret Map Ptr (proj2 Bounds) Tail)|].
destruct(journal_tail_checked mid t base buf ret Map Bind Ptr Abuf ltac:(lia) ltac:(lia) (proj2 Bounds) Tail)as(stop & H & A & End & Rows & Frame).
apply(records_order_frame mid t base hp buf [account_index_table] 80 (fun _=>True) Row Room (proj1(evaluate_invariants _ _ _ _ Tail))).
- intros r [<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a Bound _;apply(Frame a Bound);intros r [].
Qed.
End QchD.

Module Qb76.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import Qab QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.
Import QdF QchD Qbv QdZ.
Theorem state_init_table_before_key {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base lo buf,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord buf) /\
w2n base+80<=w2n lo /\records_in_order t base lo buf [account_index_table].
Proof.
intros M Arenas Run;set(root:=function_body guestFn_state_init) in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)
as(u & last & Path & At & _ & Whole).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(arena_check_sound _ block_setup_env_sound (before_mark block_allocation_mark root)
ltac:(vm_compute;reflexivity) s pre _ M Arenas Cut Logic.I) as (base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data) as G;change(globals pre=globals u) in G;unfold arena_pointers in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At) as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 base (proj1 Mu)(proj1 Ptr) Limit eq_refl Alloc) as(Room & High & Al & Gl).
set(h:=heap_next base(n2w 80)) in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base)) by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:heap_ptr_at mid h) by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Mm) initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(return_after_store _ _ _ _ _ _ Init)as(y & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gy).
destruct(record_sequence_prefix (strlit "bs")80 block_rows block_extra y last base h ret (or_intror eq_refl) block_rows_checked
(mapped_preserved _ _ _ _ Store Mm) ltac:(rewrite Gy;exact B) ltac:(unfold heap_ptr_at;rewrite Gy;exact H) Al ltac:(lia) Room High Tail)as(q & lo & (PtrLo & AlLo & Bounds & _) & Mq & _ & Gq & Extra).
destruct(block_index_before_storage_key q last base lo ret Mq Gq PtrLo AlLo ltac:(lia) ltac:(lia) (proj2 Bounds) Extra)as(buf & Kbuf & Table).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd Keep) as G2;change(globals t=globals last) in G2.
pose proof(mapped_preserved _ _ _ _ Run M) as Mt;pose proof(mapped_preserved _ _ _ _ Whole Mu) as Ml.
assert(Dom:memaddrs t=memaddrs last) by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,lo,buf;split;[rewrite G2;exact Binding|split;[rewrite G2;exact Kbuf|split;[lia|]]].
apply(records_order_frame last t base lo buf _ 80 (fun _=>True) Table ltac:(lia) Dom).
- intros r [<-|[]];split;[reflexivity|exact Logic.I].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qb76.

Module Qc8J.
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
Import QT QU Qaj Qft Qdw Qba QfW Qkl QaC QaI QY.
Open Scope N_scope.
Import QfY Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import alignment.
Import Qha QcP QbFj QsL QdS.
Import Q4s QjQ.
Theorem exact_array_frontier {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t (heap_next (heap_next nodes (n2w((cap+1)*32))) (n2w((cap+1)*8))).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
assert(G:globals z=globals w)by(exact(globals_check_sound _ copy_globals_env order_init eq_refl w z _ Cw Init)).
unfold heap_ptr_at;rewrite <-Gout,<-Gfinal,G;rewrite <-OrderExact,<-StopExact;exact Hstop.
Qed.
End Qc8J.

Module Qc8K.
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
Import QT QU Qaj Qft Qdw Qba QfW Qkl QaC QaI QY.
Open Scope N_scope.
Import QfY Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import QgY QaT.
Import Qb7G QbFj.
Import Q4s Qp4 Qc8J QjQ.
Import alignment.
Definition array_end nodes cap:=heap_next (heap_next nodes (n2w((cap+1)*32))) (n2w((cap+1)*8)).
Definition table_end tab len raw:=array_end (initial_node_array tab len raw) (N.max 2(w2n raw)).
Theorem init_exact_frontier {F} (s t:state 64 F) tab keys len stride raw cap ret:
aligned 3 keys ->code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> heap_ptr_at t (array_end (heap_next keys (n2w(cap+1)*stride)%w) cap).
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv) as Cz.
pose proof(exact_array_frontier z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail)as Result.
unfold heap_ptr_at;rewrite <-GE,<-Exact;exact Result.
Qed.
Theorem constructor_exact_frontier {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t (table_end tab len raw).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_frontier _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
assert(Le:has_word entry(strlit "key_len")len) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn [eval extra.OPT_MMAP] in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v) in V;injection V as <-.
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert(Result:heap_ptr_at z (array_end (heap_next keys (n2w(N.max 2(w2n raw)+1)*table_stride len)%w) (N.max 2(w2n raw)))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_exact_frontier _ _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_exact_frontier before _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold heap_ptr_at,table_end,initial_node_array;rewrite <-GE,<-Exact;exact Result.
Qed.
End Qc8K.

Module Qc8L.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7 Qoc QiS.
Import Qaj QaA QaJ Qdl Qbw Qc8K Qps Qb8 Qwu.
Definition row_end (hp:word 64)(r:record_table):=table_end hp (n2w(record_key_size r)) (n2w(2*record_half r)).
Definition rows_end(rows:list record_table)(hp:word 64):=List.fold_left row_end rows hp.
Lemma record_call_end {F}(s t:state 64 F)hp size half:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->(N.max 2(w2n(n2w(2*half):word 64))+1)*32<dimword 64 ->
evaluate(local_table_constructor size half,s)=(None,t) ->heap_ptr_at t (table_end hp (n2w size) (n2w(2*half))).
Proof.
intros M Hp Lim Small Run;destruct(returning_local_call s t (Some(strlit "t")) _ _ Run)as(p & ls & sh & ret & fin & (vs & A & Lookup & Tick) & E & Frame & Loc).
cbn[constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(heap_ptr_at(state_frame t)(table_end hp(n2w size)(n2w(2*half))));rewrite Frame;lazymatch type of E with evaluate(_,?en)=_=>exact(constructor_exact_frontier en fin hp (n2w size)(n2w(2*half)) ret (proj1 M) Hp Lim eq_refl eq_refl Small E)end.
Qed.
Theorem record_sequence_end {F}name rows tail (s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall r,List.In r rows ->(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64) ->
evaluate(fold_right(record_chain name)tail rows,s)=(Some(panSem.Return ret),t) ->
exists mid,mapped mid /\heap_ptr_at mid (rows_end rows hp) /\w2n(rows_end rows hp)<=w2n heap_limit /\evaluate(tail,mid)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction rows as[|r more IH];intros s hp M Hp Lim Small E;[exists s;auto|].
change(evaluate(record_chain name r (fold_right(record_chain name)tail more),s)=(Some(panSem.Return ret),t))in E.
unfold record_chain in E;destruct(returning_sequence (local_table_constructor _ _) _ s t ret eq_refl E)as(u & A & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Put & Next).
pose proof(record_call_end s u hp _ _ M Hp Lim (Small r(or_introl eq_refl)) A)as End.
pose proof(mapped_preserved _ _ _ _ A M)as Mu;destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Hi:w2n(row_end hp r)<=w2n heap_limit).
{ destruct(table_run_floor s u (local_table_constructor _ _) None (w2n hp) eq_refl M ltac:(exists hp;split;[exact Hp|lia]) A (or_introl eq_refl))as(q & Q & _ & Bound).
change(heap_ptr_at u(row_end hp r))in End;unfold heap_ptr_at in Q,End;rewrite End in Q;injection Q as <-;exact Bound. }
apply(IH v (row_end hp r) (mapped_preserved _ _ _ _ Put Mu) ltac:(unfold heap_ptr_at;rewrite G;exact End) Hi (fun a H=>Small a(or_intror H)) Next).
Qed.
End Qc8L.

Module Qaz.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import Qab QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.
Import QdF QchD Qbv QdZ.
Import Qc8L.
Definition block_key_address (base:word 64):=rows_end [account_index_table] (rows_end block_rows (heap_next base(n2w 80))).
Lemma block_row_size r:List.In r (block_rows++[account_index_table]) ->
(N.max 2(w2n(n2w(2*record_half r):word 64))+1)*32<dimword 64.
Proof. cbn[block_rows List.app List.In];intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. Qed.
Theorem state_init_key_address {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord(block_key_address base)).
Proof.
intros M Arenas Run;set(root:=function_body guestFn_state_init) in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)
as(u & last & Path & At & _ & Whole).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(arena_check_sound _ block_setup_env_sound (before_mark block_allocation_mark root)
ltac:(vm_compute;reflexivity) s pre _ M Arenas Cut Logic.I) as (base & fp & sp & Ptr & Ord).
pose proof(f_equal snd Data) as G;change(globals pre=globals u) in G;unfold arena_pointers in Ptr;rewrite G in Ptr.
destruct Ord as(Low & Limit & _);pose proof(path_mapped _ _ _ _ M At) as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 base (proj1 Mu)(proj1 Ptr) Limit eq_refl Alloc) as(Room & High & Al & Gl).
set(h:=heap_next base(n2w 80)) in *.
assert(B:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord base)) by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(H:heap_ptr_at mid h) by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mm.
assert(Binding:FLOOKUP(globals last)(strlit "bs")=Some(ValWord base)).
{ rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Mm) initialized_block_key_frame _ _ Init);exact B. }
rewrite block_initializer_shape in Init;destruct(return_after_store _ _ _ _ _ _ Init)as(y & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gy).
destruct(record_sequence_end (strlit "bs") block_rows block_extra y last h ret (mapped_preserved _ _ _ _ Store Mm)
ltac:(unfold heap_ptr_at;rewrite Gy;exact H) High (fun r In=>block_row_size r (List.in_or_app _ _ _ (or_introl In))) Tail)as(q & Mq & Hq & Hiq & Extra).
destruct(return_after_store _ _ _ _ _ _ Extra)as(v & Z1 & Rest);destruct(return_after_store _ _ _ _ _ _ Rest)as(w & Z2 & One).
destruct(store_keeps_bindings _ _ _ _ Z1)as(_ & G1);destruct(store_keeps_bindings _ _ _ _ Z2)as(_ & G2).
destruct(record_sequence_end (strlit "bs") [account_index_table] journal_tail w last (rows_end block_rows h) ret
(mapped_preserved _ _ _ _ Z2 (mapped_preserved _ _ _ _ Z1 Mq)) ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hq) Hiq
(fun r In=>block_row_size r (List.in_or_app _ _ _ (or_intror In))) One)as(end_ & Me & He & Hie & J).
pose proof(journal_returns_storage_buffer end_ last _ ret Me He Hie J)as Buf.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G2';change(globals t=globals last)in G2'.
exists base;rewrite G2';exact(conj Binding Buf).
Qed.
End Qaz.

Module QcN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import Qb76 Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
empty_owned_table s hp tab 20 24 no_segments /\w2n tab+88<=w2n(block_key_address bs) /\
empty_owned_table s (block_key_address bs) tab 20 24 no_segments.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight) Grow Dom Cells;split;[exact(empty_header_transport _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(empty_header_transport _ _ _ _ _ _ _ _ Tight (N.le_refl _) Dom Cells)]].
Qed.
Definition sponge_block_table {F}(s:state 64 F)(hp:word 64):=exists bs tab,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\bounded_empty_read s hp bs tab.
Lemma sponge_block_table_frame {F}(s t:state 64 F)(hp next:word 64):
sponge_block_table s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Grow G Dom Mem.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Theorem initialized_empty_sponge_table input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->
exists hp,heap_ptr_at st hp /\w2n hp<=w2n heap_limit /\sponge_block_table st hp.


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
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_record_tables _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(owner & hp & G & OwnerLow & H & _ & Limit & Rows).
destruct(state_init_after_sponge start _ _ _ M (declaration_base _ _ _ D) E Run)as(bs & Bs & Sb);rewrite G in Bs;injection Bs as <-.
pose proof(installed_initializer_arenas input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(state_init_table_before_key _ _ _ Mi Ar Run)as(bs & lo & buf & B2 & Key & Old & block & frontier & Below & (Slot & Room & Table) & Bound & _).
rewrite G in B2;injection B2 as <-.
destruct(state_init_key_address _ _ _ Mi Ar Run)as(bs & B2 & Address);rewrite G in B2;injection B2 as <-.
rewrite Key in Address;injection Address as Eq.
destruct(returned_initializer_key_floor start _ _ _ M (declaration_base _ _ _ D) E Run)as(w & K & stop & Ptr & Floor & Fits);change(FLOOKUP(globals last)sk_key=Some(ValWord w))in K;rewrite Key in K;injection K as <-.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp;split;[exact H|split;[lia|]];exists owner,block;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]].
split;[apply(empty_header_transport _ _ _ hp _ _ _ _ Table ltac:(lia) eq_refl);reflexivity|].
rewrite <-Eq;split;[lia|apply(empty_header_transport _ _ _ buf _ _ _ _ Table Bound eq_refl);reflexivity].
Qed.

Import QeK QaV Qbr QdV Qbm.
End QcN.

Module QAl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Definition block_read_layout {F}(s:state 64 F)(hp bs tab:word 64):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(empty_owned_table s hp tab 20 24 no_segments \/live_heap_table s hp tab 20 24).
End QAl.

Module QU5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ QcN QdA Qap.
Import QAl.
Theorem first_block_read_layout {F}(s t:state 64 F)hp bs tab ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72 tab ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n tab ->w2n tab+88<=w2n hp ->
empty_owned_table s hp tab 20 24 no_segments ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\block_read_layout t hp bs tab.
Proof.
intros M B Slot Low Gap Fit Initial Run.
destruct(empty_block_read_frame s t bs tab hp 20 24 ret M B Slot Initial Run)as(G & Live & _).
split;[exact G|split;[rewrite G;exact B|split]].
- destruct(returning_block_mark s t bs tab ret (proj1 M) B Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
change(empty_owned_table(state_frame s)hp tab 20 24 no_segments)in Initial;rewrite <-Entry in Initial.
destruct Initial as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell.
change(memory(state_frame t)(bs+n2w 72)%w=memory(state_frame s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
refine(empty_setter_outside en fin tab(n2w 1)20 24 ks ns ord(n2w 0)(2*half) _ v Me T V Zero Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay Body _ _).
left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Low(conj Gap(conj Fit(or_intror Live)))).
Qed.
End QU5.

Module QWm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Theorem live_block_read_fields {F}(s t:state 64 F)bs tab hp key ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72 tab ->
88<=w2n bs ->w2n bs+80<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
live_heap_table s hp tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
(forall ks ns ord cap pos next,ready_routed_table s tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20) ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot t bs 72 tab /\live_heap_table t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Q Run.
destruct(returning_block_mark s t bs tab ret (proj1 M) Bs Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold has_word in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,ready_routed_table en tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20).
{ intros ks ns ord cap pos next R;apply(Q ks ns ord cap pos next);change(ready_routed_table(state_frame s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact R. }
destruct(insert_live_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 Live He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (function_body guestFn_record_pre_state_read,s) (proj1 M) (proj2(block_read_keys _ (or_intror eq_refl))) _ _ Run);exact Bs.
- split;[|change(live_heap_table(state_frame t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell;change(memory(state_frame t)(bs+n2w 72)%w=memory(state_frame s)(bs+n2w 72)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half) next hp key (n2w 1) v bs 80 Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo ltac:(lia) ltac:(lia) _ Body _ _).
+ right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold table_outside_segment,segment_apart;repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QWm.

Module QVy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Definition resident_block_key {F}(s:state 64 F)hp tab key:=forall ks ns ord cap pos next,
ready_routed_table s tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20.
Lemma older_block_key {F}(s:state 64 F)hp tab key:w2n key+27<=w2n tab ->w2n tab<=w2n hp ->resident_block_key s hp tab key.
Proof.
intros Older Fit ks ns ord cap pos next Ready;pose proof Ready as((Layout & _) & _);pose proof Layout as(_ & Gap & _).
split;[apply query_below_header;lia|split;[lia|apply(query_before_arrays s tab ks ns ord pos 20 24 cap key Layout);[apply query_below_header;lia|lia]]].
Qed.
Theorem record_block_read_layout {F}(s t:state 64 F)hp bs tab key ret:
mapped s ->block_read_layout s hp bs tab ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "addr")key ->resident_block_key s hp tab key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t stop bs tab.
Proof.
intros M (B & S & Low & Gap & Fit & [Empty|Live]) Hp A Hi K Q Run.
- destruct(first_block_read_layout s t hp bs tab ret M B S Low Gap Fit Empty Run)as(G & L).
exists hp;split;[unfold heap_ptr_at;rewrite G;exact Hp|split;[exact A|split;[lia|exact L]]].
- assert(88<=w2n sponge_frontier /\ sourceBase<=w2n sponge_frontier)by(vm_compute;split;discriminate).
destruct(live_block_read_fields s t bs tab hp key ret M B S ltac:(lia) Gap ltac:(lia) Fit Live Hp A Hi K Q Run)as(stop & P & Al & Lim & Bt & St & Lt).
exists stop;split;[exact P|split;[exact Al|split;[exact Lim|unfold block_read_layout;split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[lia|right;exact Lt]]]]]]]].
Qed.
End QVy.

Module Qi9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qg5 Qi7 Qjb QcC Qdi Qaf Qax.
Import QAl QcN.
Import Qa8 QcP Qap.
Definition owned_block_read_layout {F}(s:state 64 F)(hp bs tab:word 64)(owns:word 64->N->Prop):=
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 tab /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n tab /\w2n tab+88<=w2n hp /\
(forall base bytes,owns base bytes ->segment_apart base bytes bs 80) /\
(empty_owned_table s hp tab 20 24 owns \/owned_heap_table s hp tab 20 24 (separated_segments owns tab 24)).
Lemma segment_frame_away {F}(s t:state 64 F)base bytes seg len a:
unchanged_around_bytes s t (w2n base) bytes ->segment_apart base bytes seg len ->
contained_word seg len a ->memory t a=memory s a.
Proof. intros Keep [A|B] [Low High];apply Keep;lia. Qed.
Theorem owned_block_read_write {F}(s t:state 64 F)hp bs tab owns base bytes:
owned_block_read_layout s hp bs tab owns ->owns base bytes ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n base) bytes ->
owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Outside & Shape) Member G Dom End Keep.
assert(Cell:forall ptr off len,segment_apart base bytes ptr len ->off+8<=len ->w2n ptr+len<=w2n hp ->
gas_cell t ptr off=gas_cell s ptr off).
{ intros ptr off len Away Bound Room;unfold gas_cell;apply(segment_frame_away _ _ _ _ _ _ _ Keep Away).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|rewrite(Cell bs 72 80 (Outside _ _ Member) ltac:(lia) ltac:(lia));exact Slot]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Count & Twice & Min & Ak & An & Ao & Hi)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros off Small;apply(Cell tab off 88 (proj1(Sep _ _ Member)));lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom End).
destruct(Sep _ _ Member)as(A & Bk & C & O);intros seg len a Segment In.
apply(segment_frame_away _ _ _ _ seg len _ Keep);[destruct Segment as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption|exact In].
Qed.
Theorem owned_block_storage_key {F}(s t:state 64 F)hp bs tab owns buf ret:
owned_block_read_layout s hp bs tab owns ->owns buf 64 ->mapped s ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t hp bs tab owns.
Proof.
intros Layout Member M G Room Run;destruct(storage_key_range s t buf ret (proj1 M) G ltac:(lia) Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & End & _).
apply(owned_block_read_write s t hp bs tab owns buf 64 Layout Member);[rewrite Gl;reflexivity|exact D|exact End|].
intros a [A|B];apply Keep;lia.
Qed.
Lemma older_empty_block_owned {F}(s:state 64 F)limit hp (owns:word 64->N->Prop):
sponge_block_table s limit ->w2n limit<=w2n hp ->
(forall b n,owns b n ->w2n limit<=w2n b) ->exists bs tab,owned_block_read_layout s hp bs tab owns.
Proof.
intros(bs & tab & Bs & Slot & Low & Gap & Fit & (ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _) & _) Grow Above.
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split]]]]].
- intros b n Member;right;specialize(Above _ _ Member);lia.
- left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]]]]].
intros b n Member;specialize(Above _ _ Member);pose proof Lay as((_ & Nend & _) & _ & Kend & _).
unfold table_outside_segment;repeat split;right;lia.
Qed.
End Qi9.

Module QRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Lemma owned_block_layout_forget {F}(s:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->block_read_layout s hp bs tab.
Proof.
intros(B & S & Lo & Gap & Fit & _ & Shape);split;[exact B|split;[exact S|split;[exact Lo|split;[exact Gap|split;[exact Fit|]]]]].
destruct Shape as[(ks & ns & ord & h & Lay & Head & Zero & Min & Ak & An & Ao & End & _)|(ks & ns & ord & h & pos & next & _ & Live)].
- left;exists ks,ns,ord,h;split;[exact Lay|split;[exact Head|split;[exact Zero|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n H;contradiction.
- right;exists ks,ns,ord,h,pos,next;exact Live.
Qed.
Theorem record_owned_block_read {F}(s t:state 64 F)hp bs tab key ret owns:
mapped s ->owned_block_read_layout s hp bs tab owns ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
has_word s(strlit "addr")key ->resident_block_key s hp tab key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\owned_block_read_layout t stop bs tab owns.
Proof.
intros M L Hp Ah Hi Bounds Key Query Run.
destruct(record_block_read_layout s t hp bs tab key ret M (owned_block_layout_forget _ _ _ _ _ L) Hp Ah Hi Key Query Run)as(stop & Ptr & Al & Span & Bt & St & Low & Gap & Fit & _).
destruct L as(B & Slot & _ & _ & _ & Outside & Table).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Span|split;[exact Bt|split;[exact St|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[exact Outside|right]]]]]]]]].
destruct(returning_block_mark s t bs tab ret (proj1 M) B Slot Run)as(en & fin & v & actual & Entry & Exit & Addr & T & K & V & Body).
unfold has_word in Addr,Key;rewrite Key in Addr;injection Addr as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
assert(Hf:heap_ptr_at fin stop)by(change(heap_ptr_at(state_frame t)stop)in Ptr;rewrite Exit in Ptr;exact Ptr).
change(owned_heap_table(state_frame t)stop tab 20 24 (separated_segments owns tab 24));rewrite Exit.
destruct Table as[Empty|Live].
- change(empty_owned_table(state_frame s)hp tab 20 24 owns)in Empty;rewrite <-Entry in Empty.
destruct(first_owned_table_insert en fin tab hp 20 24 owns key (n2w 1) v Empty Bounds He Hi Me T K V Body)as(P & R & _).
unfold heap_ptr_at in P,Hf;rewrite Hf in P;injection P as <-;exact R.
- change(owned_heap_table(state_frame s)hp tab 20 24 (separated_segments owns tab 24))in Live;rewrite <-Entry in Live.
assert(Base:sourceBase<=w2n tab)by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(insert_owned_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 _ Live
ltac:(intros ks ns ord cap ns' ord' Sep Nodes Order b len H;destruct(Sep b len H)as(Header & _);destruct(Bounds b len H)as(_ & _ & End);split;[exact Header|split;[left;lia|split;left;lia]])
He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(Query ks ns ord cap pos next);change(ready_routed_table(state_frame s)tab ks ns ord 20 24 cap pos next);rewrite <-Entry;exact Ready)
Me T K V Body)as(q & P & _ & _ & R).
unfold heap_ptr_at in P,Hf;rewrite Hf in P;injection P as <-;exact R.
Qed.
End QRR.

Module QbFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import QVy Qdq.
Definition around_code (lo hi:word 64) (keys nodes order:word 64)(cap:N):=w2n order+(cap+1)*8<=w2n lo \/w2n hi<=w2n keys.
Theorem second_mark_arrays_around_code {F}(s t:state 64 F) owner tab frontier hp key ct ce:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 8 tab ->
sourceBase<=w2n tab ->w2n tab+88<=w2n frontier ->w2n frontier<=w2n ct ->w2n ct+88<=w2n ce ->w2n ce<=w2n hp ->
live_heap_table s frontier tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists stop,heap_ptr_at t stop /\owned_heap_table t stop tab 20 24 (around_code ct ce).
Proof.
intros M Ts Slot Base Fit Older Ct Limit Live Hp Ah Hi K Old Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) Ts Slot K Run)as(en & fin & v & T & Key & Value & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)frontier tab 20 24)in Live;rewrite <-Entry in Live.
assert(Owned:owned_heap_table en hp tab 20 24 (around_code ct ce)).
{ destruct Live as(ks & ns & ord & half & pos & next & R & N & Twice & Min & Ak & An & Ao & End).
exists ks,ns,ord,half,pos,next;split;[left;lia|split;[exact R|split;[exact N|split;[exact Twice|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]]]. }
destruct(insert_owned_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 (around_code ct ce) Owned
ltac:(intros;right;lia) He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl
ltac:(intros ks ns ord cap pos next Ready _;apply(older_block_key en hp tab key Old ltac:(lia) ks ns ord cap pos next Ready))
Me T Key Value Body)as(stop & H & Al & Bounds & Out).
exists stop;split;[change(heap_ptr_at(state_frame t)stop)|change(owned_heap_table(state_frame t)stop tab 20 24 (around_code ct ce))];rewrite Exit;assumption.
Qed.
End QbFD.

Module QWz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qg5 Qi7 Qjb QcC Qdi Qaf Qax.
Import QAl QcN.
Import QbFD.
Lemma owned_table_word_frame {F}(s t:state 64 F)tab hp P:
owned_heap_table s hp tab 20 24 P ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_heap_table t hp tab 20 24 P.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End) Dom Byte Keep.
exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Range) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg bytes a Member (Start & Last);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) hp Lay End seg bytes Member)as Z.
pose proof Lay as((NF & NE & _) & KF & KE & _);apply Keep;destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QWz.

Module Q2W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Definition block_middle (low high b:word 64)(bytes:N):=88<=w2n b /\24<=bytes /\w2n low<=w2n b /\w2n b+bytes<=w2n high.




Lemma block_middle_frame {F}(s t:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape) G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;apply(owned_table_word_frame s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Q2W.

Module QaX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Import alignment.
Import Qb9 QcS Qcf QaJ Qej QcE QaD.
Record table_arrays:={array_keys:word 64;array_nodes:word 64;array_order:word 64;array_half:N}.
Definition array_capacity a:=2*array_half a.
Definition array_segments tab stride a:=table_segment tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition table_contents {F}(s:state 64 F)(hp tab:word 64) size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
((insertion_table_layout s tab ks ns ord(n2w 0)size stride cap /\node_header s tab(n2w 0)(n2w 1)cap stride /\root_known_empty s tab) \/
exists pos next,ready_routed_table s tab ks ns ord size stride cap pos next /\0<w2n next<=cap /\w2n next=2*w2n pos).
Lemma table_contents_segments {F}(s:state 64 F) hp tab size stride a:
table_contents s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,array_segments tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Low Str.
assert(L:exists pos,insertion_table_layout s tab(array_keys a)(array_nodes a)(array_order a)pos size stride(array_capacity a)).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;repeat split;nia.
Qed.
Lemma table_contents_frame {F}(s t:state 64 F)hp stop tab size stride lanes a:
table_contents s hp tab size stride a ->w2n hp<=w2n stop ->table_key_width size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,array_segments tab stride a b n ->contained_word b n cell ->memory t cell=memory s cell) ->
table_contents t stop tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape)Grow Width Lanes Dom Byte Same.
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|]]]]].
destruct Shape as[(Layout & Head & Empty)|(p & q & Ready & Range & Twice)].
- left;pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Cell:forall i,i<=80 ->gas_cell t tab i=gas_cell s tab i).
{ intros i B;unfold gas_cell;apply(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes a));lia);lia. }
assert(Slot:forall i v,i<=80 ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v B [D V];split;[now rewrite Dom|now rewrite Cell]. }
split.
+ pose proof(proj1 Layout)as R;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ split;[intros i v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head i v Cases)]|unfold root_known_empty;rewrite Cell by lia;exact Empty].
- right;exists p,q;split;[exact(frame_routed_table s t tab _ _ _ size stride lanes _ p q Ready (proj2 Range) Ak Lanes Width Dom Byte Same)|auto].
Qed.
End QaX.

Module QnZ.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qi7 Qeb Qb9.
Import QGo Qbq4 QoY Qra QfW.
Definition pool_head (slots:list(word 64)):=hd (n2w 0) slots.
Fixpoint pool_links {F}(s:state 64 F) nodes (slots:list(word 64)):Prop:=
match slots with []=>True |i::rest=>node_link s nodes i 0 (pool_head rest) /\pool_links s nodes rest end.
Definition free_node_pool {F}(s:state 64 F) tab nodes (frontier:word 64) (live:word 64->Prop) slots:=
leaf_table_slot s tab 72 (pool_head slots) /\NoDup slots /\
Forall(fun i:word 64=>0<w2n i<w2n frontier /\~live i)slots /\pool_links s nodes slots.
Definition pool_balance (count frontier:word 64)(slots:list(word 64)):=
w2n frontier=(if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots).
Lemma pool_links_frame {F}(s t:state 64 F) nodes slots:
pool_links s nodes slots ->(forall i,List.In i slots ->memory t(node_field_word nodes i(n2w 0))=memory s(node_field_word nodes i(n2w 0))) ->
pool_links t nodes slots.
Proof.
induction slots as[|i rest IH];intros L Frame;[exact I|].
destruct L as(Head & Tail);split;[unfold node_link in *;rewrite Frame by(now left);exact Head|].
apply IH;[exact Tail|intros j J;apply Frame;now right].
Qed.
Theorem pop_free_node {F}(s t:state 64 F) tab nodes frontier live i rest cap ret:
free_node_pool s tab nodes frontier live (i::rest) ->nodes_separate tab nodes cap ->w2n frontier<=cap+1 ->
leaf_table_slot s tab 40 nodes ->memaddrs s(node_field_word nodes i(n2w 0)) ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\ ~List.In i rest /\ ~live i /\
free_node_pool t tab nodes frontier live rest /\forall a,a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros([D H] & Dist & All & Link & Tail) Sep N Ns Access Code T Run.
inversion Dist as[|? ? Fresh Unique];subst.
inversion All as[|? ? [Inside Dead] Other];subst.
assert(NZ:i<>n2w 0) by(intro E;subst i;change(0<0<w2n frontier) in Inside;lia).
destruct(allocate_free_node_result s t tab i ret T D H NZ Run) as(-> & Frame).
destruct(allocate_free_node_head s t tab nodes i (pool_head rest) _ Code Ns (conj Link Access) T D H NZ Run) as(G & Top).
split;[reflexivity|split;[exact G|split;[exact Fresh|split;[exact Dead|split;[|exact Frame]]]]].
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|exact Top]|].
split;[exact Unique|split;[exact Other|]];apply(pool_links_frame s t nodes rest Tail).
intros j J;rewrite Forall_forall in Other;specialize(Other j J);apply Frame;intro E.
apply(header_outside_nodes tab nodes cap j(n2w 0)72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity));symmetry;exact E.
Qed.
End QnZ.

Module QJw.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qi7 Qeb Qb9.
Import QGo Qbq4 QoY Qra QfW.
Import QnZ QJk.
Lemma pool_word (m:word 64->word_lab 64) addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Fixpoint check_pool_nodes (m:word 64->word_lab 64)(nodes frontier:word 64)(live:word 64->bool)(slots:list(word 64)):bool:=
match slots with []=>true |i::rest=>
(0<?w2n i) && (w2n i<?w2n frontier) && negb(live i) &&
negb(existsb(fun j=>bool_decide(i=j))rest) &&
bool_decide(theWord(m(node_field_word nodes i(n2w 0)))=pool_head rest) &&
check_pool_nodes m nodes frontier live rest end.
Lemma absent_pool_slot (i:word 64) rest:
negb(existsb(fun j=>bool_decide(i=j))rest)=true <->~List.In i rest.
Proof.
rewrite Bool.negb_true_iff;split.
- intros No In;assert(Yes:existsb(fun j=>bool_decide(i=j))rest=true)
by(apply existsb_exists;exists i;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
- intros Not;destruct(existsb _ rest) eqn:E;[|reflexivity];apply existsb_exists in E as(j & J & Eq).
apply bool_decide_spec in Eq;subst j;contradiction.
Qed.
Theorem check_pool_nodes_exact {F}(s:state 64 F)nodes frontier live slots:
check_pool_nodes(memory s)nodes frontier live slots=true <->
NoDup slots /\Forall(fun i:word 64=>0<w2n i<w2n frontier /\~(live i=true))slots /\pool_links s nodes slots.
Proof.
induction slots as[|i rest IH];cbn [check_pool_nodes pool_links].
- split;[intros;split;[constructor|split;constructor]|reflexivity].
- rewrite !Bool.andb_true_iff,absent_pool_slot,!N.ltb_lt,Bool.negb_true_iff,IH.
split.
+ intros(Ch & Uni & Safe & Links);destruct Ch as [[[[L U] Dead] Fresh] Link].
apply bool_decide_spec in Link;split;[now constructor|split;[constructor;[split;[lia|congruence]|exact Safe]|]].
split;[unfold node_link;rewrite <-(Link);apply pool_word|exact Links].
+ intros(Uni & Safe & Lk & More);inversion Uni as[|? ? Fresh Unique];subst;inversion Safe as[|? ? [[L U] Dead] Valid];subst.
assert(B:live i=false) by(destruct(live i);auto;contradiction).
assert(Link:bool_decide(theWord(memory s(node_field_word nodes i(n2w 0)))=pool_head rest)=true)
by(apply bool_decide_spec;unfold node_link in Lk;rewrite Lk;reflexivity).
tauto.
Qed.
Definition check_free_pool (m:word 64->word_lab 64)(tab nodes count frontier:word 64) live slots:=
bool_decide(theWord(m(tab+n2w 72)%w)=pool_head slots) &&
(w2n frontier =? (if w2n count=?0 then 1 else 2*w2n count)+N.of_nat(length slots)) &&
check_pool_nodes m nodes frontier live slots.
Theorem reflected_pool_exact {F}(s:state 64 F)tab nodes count frontier live slots:
memaddrs s(tab+n2w 72)%w ->
(check_free_pool(memory s)tab nodes count frontier live slots=true <->
free_node_pool s tab nodes frontier(fun i=>live i=true)slots /\pool_balance count frontier slots).
Proof.
intro D;unfold check_free_pool;rewrite !Bool.andb_true_iff,N.eqb_eq,check_pool_nodes_exact.
split.
- intros(Pair & Unique & Ok & Links);destruct Pair as[Head Bal];apply bool_decide_spec in Head.
split;[split;[split;[exact D|unfold gas_cell;rewrite <-Head;apply pool_word]|auto]|exact Bal].
- intros(([Domain H] & Unique & Ok & Links) & Bal);split;[split;[apply bool_decide_spec;unfold gas_cell in H;rewrite H;reflexivity|exact Bal]|auto].
Qed.
End QJw.

Module Qef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Import alignment.
Import Qb9 QaJ Qej QaD.
Import QaX QwB QB2 QnZ QJw Qe7 QcS Qcf Qjj QcE.
Definition reusable_table_contents {F}(s:state 64 F)(hp tab:word 64)size stride a:=
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=array_capacity a in
1<=array_half a /\aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n hp /\
exists pos next live slots,insertion_table_layout s tab ks ns ord pos size stride cap /\node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\
(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\root_known_empty s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,routed_index s tab ns ord root size pos cap live tag(fun i=>Qjj.slot_address ks i stride))).
Lemma fresh_empty_pool {F}(s:state 64 F)tab ns next cap stride live:
node_header s tab(n2w 0)next cap stride ->free_node_pool s tab ns next live [].
Proof.
intros H;split;[exact(H 72 _ (or_introl eq_refl))|split;[constructor|split;constructor]].
Qed.
Theorem fresh_contents_reusable {F}(s:state 64 F)hp tab size stride a:
table_contents s hp tab size stride a ->reusable_table_contents s hp tab size stride a.
Proof.
intros(Min & Ak & An & Ao & End & Shape);split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
destruct Shape as[(Layout & Head & Empty)|(pos & next & ((Layout & Head) & root & live & tag & Idx & Bound) & Range & Twice)].
- exists(n2w 0),(n2w 1),(fun _:word 64=>False),([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply fresh_empty_pool;exact Head|split;[reflexivity|]]]].
split;[change(0<1<=2*array_half a);lia|split;[intros i Bad;contradiction|left;auto]].
- exists pos,next,live,([]:list(word 64));split;[exact Layout|split;[exact Head|split;[eapply fresh_empty_pool;exact Head|]]].
assert(P:0<w2n pos)by lia;assert(Nz:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);split;[unfold pool_balance;rewrite Nz;change(w2n next=2*w2n pos+0);lia|].
split;[exact Range|split;[exact Bound|right;split;[exact P|exists root,tag;exact Idx]]].
Qed.
Lemma table_contents_free_head {F}(s:state 64 F)hp tab size stride a:
table_contents s hp tab size stride a ->gas_cell s tab 72=panSem.Word(n2w 0).
Proof.
intros(_ & _ & _ & _ & _ & [(L & Head & _)|(p & q & ((_ & Head) & _) & _)]);
exact(proj2(Head 72 _ (or_introl eq_refl))).
Qed.
Lemma released_head_excludes_fresh {F}(s:state 64 F)hp tab ns size stride a next live leaf slots:
leaf<>n2w 0 ->free_node_pool s tab ns next live(leaf::slots) ->~table_contents s hp tab size stride a.
Proof.
intros Nz ((D & H) & _) Fresh;pose proof(table_contents_free_head s hp tab size stride a Fresh)as Old;rewrite Old in H;injection H as Eq;apply Nz;exact(eq_sym Eq).
Qed.
End Qef.

Module QJG.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QaD QbH.
Import QkR Qdw QiT Qh7 QjW QkE Qju Qh9 Qjj QhM QY.
Import Qg5 QQi QPZ.
Import Qjq QCW.
Import QVx.

Import Qi7 Qeb Qb9.
Import QGo Qbq4 QoY Qra QfW.
Import QnZ QJk.
Theorem remove_last_live_node {F}(s t:state 64 F) tab nodes root bytes cap next slots:
free_node_pool s tab nodes next (fun i=>i=root) slots ->pool_balance(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap+1 ->nodes_separate tab nodes cap ->
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->leaf_table_slot s tab 24(n2w 1) ->
ordered_nodes s nodes(bytes*n2w 8)%w (fun i=>i=root)(fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16(n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24(n2w 0) /\leaf_table_slot t tab 56(n2w 0) /\
free_node_pool t tab nodes next (fun _=>False)(root::slots) /\pool_balance(n2w 0)next(root::slots).
Proof.
intros(Free & Unique & All & Links) Bal Iroot Max Sep C T Len Nodes Root Count Tree Back Run.
destruct(public_singleton_removed s t tab nodes root bytes (pool_head slots) cap C T Sep ltac:(lia) Len Nodes Root Count Free Tree Back Run)
as(Zero & Empty & Head & Link & Frame).
split;[exact Zero|split;[exact Empty|split]].
- split;[exact Head|].
rewrite Forall_forall in All;split.
+ constructor;[intro H;exact(proj2(All root H)eq_refl)|exact Unique].
+ split.
* constructor;[split;[exact Iroot|auto]|rewrite Forall_forall;intros j J;split;[exact(proj1(All j J))|auto]].
* split;[exact Link|apply(pool_links_frame s t nodes slots Links)].
intros j J;destruct(All j J) as(R & Diff);apply Frame.
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 24 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 56 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
1:exact(fun E=>header_outside_nodes tab nodes cap j (n2w 0) 72 Sep ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) (eq_sym E)).
intro E;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in E.
destruct Sep as(_ & Safe & _);rewrite (bounded_node_field nodes j (n2w 0) cap Safe ltac:(lia) ltac:(reflexivity)),(bounded_node_field nodes root (n2w 0) cap Safe ltac:(lia) ltac:(reflexivity)) in E;lia.
- unfold pool_balance in *;change(w2n next=2+N.of_nat(length slots)) in Bal.
change(w2n next=1+N.of_nat(S(length slots)));lia.
Qed.
End QJG.

Module Qgx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Import alignment.
Import Qb9 QcS Qcf QaJ Qej QcE QaD.
Import QaX.
Definition segments_avoid (owns:word 64->N->Prop) tab stride a:=
separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a).
Lemma unpack_owned_table {F}(s:state 64 F)hp tab size stride owns:
owned_heap_table s hp tab size stride(separated_segments owns tab stride) ->
exists a,table_contents s hp tab size stride a /\segments_avoid owns tab stride a.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Range & Twice & Min & Ak & An & Ao & End).
exists(Build_table_arrays ks ns ord half);split;[|exact Sep];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;auto]]]]].
Qed.
Theorem insert_table_contents {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
table_contents s hp tab size stride a ->segments_avoid owns tab stride a ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key size cell ->exists b n,owns b n /\contained_word b n cell) ->
w2n key+size<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n tab ->
table_key_width size ->stride=8*lanes ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_contents t stop tab size stride new /\segments_avoid owns tab stride new /\
forall b n cell,owns b n ->contained_word b n cell ->memory t cell=memory s cell.
Proof.
intros(Min & Ak & An & Ao & End & Shape) Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay & Head & Empty)|(p & q & Ready & Range & Twice)].
- assert(E:empty_owned_table s hp tab size stride owns).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj Lay(conj Head(conj Empty(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))). }
destruct(first_owned_table_insert s t tab hp size stride owns key value ret E Bounds H High M T K V Run)as(Ht & R & Frame).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Post & S).
exists hp,new;exact(conj Ht(conj A(conj(conj(N.le_refl _)High)(conj Post(conj S Frame))))).
- assert(L:owned_heap_table s hp tab size stride(separated_segments owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
destruct(insert_around_segments s t tab hp key value ret size stride lanes owns L Bounds Query Fit H A High Base Width Str M T K V Run)
as((stop & P & Al & Span & R) & Frame).
destruct(unpack_owned_table _ _ _ _ _ _ R)as(new & Post & S);exists stop,new;exact(conj P(conj Al(conj Span(conj Post(conj S Frame))))).
Qed.
End Qgx.

Module Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU5 QWm QAl QbH Qey.
Import QVy Qi9.
Import QRR QWz.
Import Q2W Qg5 Qi7.
Import alignment.
Import Qb9 QcS Qcf QaJ Qej QcE QaD.
Import QaX.
Import Qgx.
Record table_instance:={table_address:word 64;table_bytes:N;table_lanes:N;table_arrays_at:table_arrays}.
Definition table_stride r:=8*table_lanes r.
Definition instance_segments r:=array_segments(table_address r)(table_stride r)(table_arrays_at r).
Definition instance_ready {F}(s:state 64 F)hp r:=
sourceBase<=w2n(table_address r) /\table_key_width(table_bytes r) /\8<=table_stride r /\
table_contents s hp (table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Definition apart_from (F:word 64->N->Prop) r:=forall b n c k,F b n ->instance_segments r c k ->segment_apart b n c k.
Lemma apart_as_segments owns r:apart_from owns r <->segments_avoid owns(table_address r)(table_stride r)(table_arrays_at r).
Proof.
split.
- intros A b n Own;unfold table_outside_segment;repeat split;apply(A b n _ _ Own);unfold instance_segments,array_segments,table_segment;auto 6.
- intros A b n c k Own Seg;destruct(A b n Own)as(Head & Keys & Nodes & Ord);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
Lemma apart_instances r q:apart_from(instance_segments r)q ->apart_from(instance_segments q)r.
Proof. intros A b n c k B C;destruct(A c k b n C B);unfold segment_apart;auto. Qed.
Definition instance_group {F}(s:state 64 F)hp (owns:word 64->N->Prop) rows:=
(forall r,List.In r rows ->instance_ready s hp r /\apart_from owns r) /\
forall r q,List.In r rows ->List.In q rows ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Definition other_segments (owns:word 64->N->Prop) rows (b:word 64)(n:N):Prop:=
owns b n \/exists r,List.In r rows /\instance_segments r b n.
Definition replace_arrays r a:=Build_table_instance(table_address r)(table_bytes r)(table_lanes r)a.
Theorem insert_in_table_group {F}(s t:state 64 F)hp owns r rows key value ret:
instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as((Base & Width & Wide & Rep) & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
destruct(insert_table_contents s t hp (table_address r)(table_bytes r)(table_stride r)(table_lanes r)(table_arrays_at r)(other_segments owns rows) key value ret
Rep (proj1(apart_as_segments _ _)Full) Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=replace_arrays r a).
assert(Apart:apart_from(other_segments owns rows)fresh)by(apply(proj2(apart_as_segments _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[|exact Frame]]]].
split.
- intros q [<-|In].
+ split;[exact(conj Base(conj Width(conj Wide New)))|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(table_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qar.

Module QKb.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Theorem singleton_release_contents {F}(s t:state 64 F) hp tab a size stride root next slots:
let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let cap:=array_capacity a in
1<=array_half a ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
insertion_table_layout s tab keys nodes order (n2w 1) size stride cap ->
node_header s tab(pool_head slots)next cap stride ->
free_node_pool s tab nodes next(fun i=>i=root)slots ->pool_balance(n2w 1)next slots ->
0<w2n root<w2n next ->w2n next<=cap ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) ->
node_link s nodes root 16(n2w 0) ->code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
reusable_table_contents t hp tab size stride a /\
check_free_pool(memory t)tab nodes(n2w 0)next(fun _=>false)(root::slots)=true /\
~table_contents t hp tab size stride a.
Proof.
intros keys nodes order cap Min Ak An Ao End (R & KL & KR & _ & Width & Len & Str & Keys & Ns & Count & Ord)
H Pool Bal Range Limit Root Tree Back Code T Run.
assert(Sep:nodes_separate tab nodes cap) by (destruct R as (Lo & NR & OR);pose proof(w2n_lt order);unfold nodes_separate;split;[lia|split;[lia|auto]]).
destruct(remove_last_live_node s t tab nodes root(n2w size)cap next slots Pool Bal Range ltac:(lia) Sep Code T Len Ns Root Count Tree Back Run)
as(Zero & Empty & New & Balanced).
destruct(public_singleton_removed s t tab nodes root(n2w size)(pool_head slots)cap Code T Sep ltac:(lia) Len Ns Root Count (proj1 Pool) Tree Back Run)
as(_ & _ & Free & _ & Frame).
assert(Keep:forall off w,off<88 ->off<>24 ->off<>56 ->off<>72 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Low D24 D56 D72 [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Valid|unfold gas_cell;rewrite Frame;[exact Old| | | |]].
1-3:intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity].
exact(header_outside_nodes tab nodes cap root(n2w 0) off Sep ltac:(lia) ltac:(reflexivity) Low). }
split.
- split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists(n2w 0),next,(fun _:word 64=>False),(root::slots);split.
+ change(insertion_table_layout t tab keys nodes order (n2w 0) size stride cap).
unfold insertion_table_layout;repeat first[assumption|solve[change(0<=cap);lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
+ split.
* intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first [exact Free|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply H;auto 8]].
* split;[exact New|split;[exact Balanced|split;[change(0<w2n next<=cap);lia|split;[intros i Bad;contradiction|left;split;[reflexivity|split;[exact(proj2 Empty)|tauto]]]]]].
- split.
+ apply(proj2(reflected_pool_exact t tab nodes(n2w 0)next(fun _=>false)(root::slots)(proj1 Free))).
split;[|exact Balanced];destruct New as(Head & Unique & All & Links);split;[exact Head|split;[exact Unique|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros i [Bounds _];split;[exact Bounds|discriminate].
+ eapply released_head_excludes_fresh;[|exact New];intro Eq;rewrite Eq in Range;change(w2n(n2w 0:word 64)) with 0 in Range;lia.
Qed.
End QKb.

Module QaY.
Import Base.
Import panSem.
Import QJ QfE.
Open Scope N_scope.
Lemma reached_return_time {F} root (start:state 64 F) body entry:
reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply child_exit_clock;assumption]]. Qed.
End QaY.

Module Qfj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qc9 QaA QJI Qb4 Qcy QaL Qao Qcp Qa5 QT Qaa QJ QN QY QZP QU.
Open Scope N_scope.
Local Opaque guest_table.
Definition constructor_tail:=match find_binding(strlit "hdr") attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qfj.

Module QdW.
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
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Definition outside_system f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(excluded_entry system_body_marker outside_system)(functions guestAst)=true /\excludes_site system_body_marker outside_system payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End QdW.

Module Qfh.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s Qad Qae QaN QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QaM QY QaI Qa2G Qa5.
Definition limit_store_tail:=Seq(gas_copy 104 88)(Seq(gas_copy 112 96)copy_tail).
Definition reaches_copy_framed(p:prog 64):=forall F(s t:state 64 F)hdr ret,
mapped s ->has_word s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached p s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hdr /\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma copy_frame_here:reaches_copy_framed limit_store_tail.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma copy_frame_store addr val off q:fixed_offset(strlit "h")addr=Some off ->off<248 ->reaches_copy_framed q ->
reaches_copy_framed(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & S & R).
assert(Hu:has_word u(strlit "h")h) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ S));exact H).
destruct(Tail F u t h r (mapped_preserved _ _ _ _ S M) Hu B R) as(pre & last & At & Run & Hp & Pl & Kept).
exists pre,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(store_keeps_bindings _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma copy_frame_alloc k sh args q:k<>strlit "h" ->k<>strlit "pl" ->reaches_copy_framed q ->
reaches_copy_framed(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E) as(vs & pc & ls & rt & v & z & end_ & Args & L & _ & Call & Cont & Run).
rewrite(proj1 M) in L;pose proof(allocating_call_memory _ _ _ _ (dec_clock s) _ _ L (proj1 M) Call) as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Hb:has_word bound(strlit "h")h) by(apply bind_other;[exact Ne|exact H]).
destruct(Tail F bound end_ h r (mapped_preserved _ _ _ _ Call M) Hb B Run) as(pre & last & At & Pay & Hp & Pl & Keep).
exists pre,last;split;[eapply reached_trans;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition after_ommers_hash:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem after_ommers_preserves_payload:reaches_copy_framed after_ommers_hash.
Proof.
unfold after_ommers_hash,byte_tail,marked_tail;cbn [prefix_target byte_prefix payload_header_body function_body guestFn_payload_header body].
repeat first[exact copy_frame_here|eapply copy_frame_store;[reflexivity|vm_compute;reflexivity|]|apply copy_frame_alloc;[discriminate|discriminate|]].
Qed.
End Qfh.

Module Qbe7.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s Qad Qae QaN QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QY QaI Qa2G Qa5.
Import Qcy Qfh QadT Qa8 Qa1 QbU QJI.
Import Qlo Qcp QaM.
Definition header_record_fields:=match payload_header_body with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition header_ommer_alloc:=match header_record_fields with Seq _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.




Definition header_write_frame(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->has_word s(strlit "h")hdr ->
w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Lemma header_clear_frame:header_write_frame(dynamic_clear(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(dynamic_clear_range s t (loc "h")(panLang.Const(n2w 248)) hdr 248 (proj1 M) H eq_refl eq_refl B E) as(L & G & Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma header_store_frame addr val off:fixed_offset(strlit "h")addr=Some off ->off<248 ->header_write_frame(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia) E) as(Mem & G).
exact(conj(proj1(store_keeps_bindings _ _ _ _ E))(conj G Mem)).
Qed.
End Qbe7.

Module QaK6.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s Qad Qae QaN QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QaM QY QaI Qa2G Qa5.
Import Qcy Qfh QadT Qa8 Qa1 QbU QJI.
Definition ommers_hash:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq ommers_hash after_ommers_hash.
Proof. reflexivity. Qed.
End QaK6.

Module Qbi8.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s Qad QaN QjB QbV QdS QaW Qcs QaA QcD QZ.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QaM QY QaI Qa2G Qa5.
Import QbU Qa1 QlN Qae QarB Qak Qa1q Qat QaT.
Lemma reached_literal_allocation {F}(start s t:state 64 F) root key tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->
reached root start (DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->
evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
globals b=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w n))) /\
w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Path Run)
as(vs & pc & ls & rt & val & z & fin & Args & Look & _ & Call & Cont & Body).
injection Args as <-. unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & H & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
Qed.
End Qbi8.

Module Qb0A.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s Qad Qae QaN QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QY QaI Qa2G Qa5.
Import Qcy Qfh QadT Qa8 Qa1 QbU QJI.
Import Qlo Qcp QaM.

Import Qbe7.
Definition all_cells_to_ommer(p:prog 64):=forall F(s t:state 64 F) ret hdr,
mapped s ->has_word s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s header_ommer_alloc u /\mapped u /\locals u=locals s /\globals u=globals s /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(header_ommer_alloc,u)=(Some(panSem.Return ret),last).
Lemma ommer_frame_done:all_cells_to_ommer header_ommer_alloc.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma ommer_frame_step x q:falls_through x=true ->header_write_frame x ->all_cells_to_ommer q ->all_cells_to_ommer(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(returning_sequence x q s t ret Fall E)as(v & X & R).
destruct(Frame F s v hdr (n2w 0) M H Fit ltac:(exact Lo) X)as(L & G & _).
assert(Hv:has_word v(strlit "h")hdr)by(unfold has_word;rewrite L;exact H).
destruct(Tail F v t ret hdr (mapped_preserved _ _ _ _ X M) Hv Lo Fit R)as(u & last & At & Mu & Lu & Gu & Keep & End).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem all_initial_header_fields:all_cells_to_ommer header_record_fields.
Proof.
unfold header_record_fields;cbn[payload_header_body function_body guestFn_payload_header body].
repeat first[exact ommer_frame_done|apply ommer_frame_step;[reflexivity|first[exact header_clear_frame|eapply header_store_frame;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qb0A.

Module QayT.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s Qad Qae QaN QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QaM QY QaI Qa2G Qa5.
Import Qcy Qfh QadT Qa8 Qa1 QbU QJI.
Import QaK6.
Theorem hash_to_payload_cells {F}(s t:state 64 F) ret hdr tmp oh st pad frontier:
mapped s ->has_word s(strlit "h")hdr ->has_word s(strlit "tmp")tmp ->has_word s(strlit "oh")oh ->
keccak_scratch_layout s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq byte_command byte_tail,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached(Seq byte_command byte_tail)s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hdr /\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out (St & Pad & As & Ap & Bst & Bp) Fit Bt Bo Of E.
destruct(after_byte_store _ _ _ _ _ _ E) as(b & Byte & More).
destruct(byte_write_range (loc "tmp") (panLang.Const(n2w 192)) s b tmp (w2n tmp) 1 Tmp ltac:(lia) Byte) as(LocB & GlB & ByteMem).
rewrite ommers_hash_site in More;destruct(returning_sequence ommers_hash after_ommers_hash b t ret eq_refl More) as(c & Hash & Tail).
pose proof(mapped_preserved _ _ _ _ Byte M) as Mb;pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh)) by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(discard_call_locals _ _ _ _ Hash) as LocC.
assert(Hc:has_word c(strlit "h")hdr) by(unfold has_word;rewrite LocC,LocB;exact H).
destruct(after_ommers_preserves_payload F c t hdr ret Mc Hc Fit Tail) as(pre & last & At & Run & Hp & Pl & Mem).
exists pre,last;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite <-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(keccak_preserves_low_cell b c (loc "tmp")(panLang.Const(n2w 1))(loc "oh") st pad oh (n2w 1) a (proj1 Mb)
ltac:(rewrite GlB;exact St) ltac:(rewrite GlB;exact Pad) O eq_refl As Ap ltac:(lia) ltac:(lia) ltac:(lia) Of Hash).
apply ByteMem;left;lia.
Qed.
End QayT.

Module Qbi9.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7 Qah.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QaM QY QaI Qa2G Qa5.
Import Qcy Qfh QadT Qa8 Qa1 QbU QJI.
Import Qbe7 QaK6 Qbi8 Qci Qad Qae QaN.
Definition header_alloc_tail:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]header_record_fields.
Definition header_raw_decl:=Dec(strlit "raw")One(header_load(strlit "pl")0)header_alloc_tail.
Definition header_tmp_alloc:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq byte_command byte_tail).
End Qbi9.

Module QfR.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7.
Import Qc9 QJ Qaag QaL QQ Qba Qlx Qaa Qaj QaM QY QaI Qa2G Qa5.
Import Qcy Qfh QadT Qa8 Qa1 QbU QJI.
Import Qbe7 QaK6 Qbi8 Qci Qad Qae QaN.
Import Qb0A QayT Qbi9 QcN Qap Qbb Qdd Qah Qab.

Example header_keeps_block_key:keeps_key(strlit "bs")after_init_name payload_header_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem payload_copy_block_table {F}(s t:state 64 F) ret hp st pad:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sponge_block_table s hp ->
keccak_scratch_layout s st pad sponge_frontier ->evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached payload_header_body s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hp /\sponge_block_table pre hp.
Proof.
intros M Hp Upper Table (St & Pad & Bounds) Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs & tab & _ & _ & _ & _ & Bound & _);lia).
change(evaluate(Dec(strlit "pl")One(header_load(strlit "si")0)header_raw_decl,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ (reached_root _ _) Run) as(v & t1 & Read & _ & R1 & E1).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R1 E1) as(raw & t2 & _ & _ & R2 & E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(reached_literal_allocation s entry t2 _ (strlit "h") header_record_fields 248 hp ret M Hp Upper eq_refl R2 E2)
as(b & lastb & Rb & Mb & Lb & Memb & Gb & First & Cap1 & Eb).
set(oh:=heap_next hp(n2w 248)) in *.
assert(Hb:has_word b(strlit "h")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64) by(pose proof(w2n_lt oh);lia).
destruct(all_initial_header_fields F b lastb ret hp Mb Hb Lo Fit Eb) as(c & lastc & Rc & Mc & Lc & Gc & Memc & Ec).
assert(Hc:heap_ptr_at c oh) by(unfold heap_ptr_at;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]header_tmp_alloc,c)=(Some(panSem.Return ret),lastc)) in Ec.
destruct(reached_literal_allocation b c lastc _ (strlit "oh") header_tmp_alloc 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d & lastd & Rd & Md & Ld & Memd & Gd & Second & Cap2 & Ed).
set(tmp:=heap_next oh(n2w 32)) in *.
assert(Hd:heap_ptr_at d tmp) by(unfold heap_ptr_at;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(reached_literal_allocation b d lastd _ (strlit "tmp") (Seq byte_command byte_tail) 8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e & laste & Re & Me & Le & Meme & Ge & Third & Cap3 & Ee).
assert(He:has_word e(strlit "h")hp) by(unfold has_word;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:has_word e(strlit "oh")oh) by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:has_word e(strlit "tmp")tmp) by(unfold has_word;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:keccak_scratch_layout e st pad sponge_frontier) by(unfold keccak_scratch_layout;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(hash_to_payload_cells e laste ret hp tmp oh st pad sponge_frontier Me He Te Oe Ke Fit ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt tmp);lia) Ee)as(pre & last & At & Pay & H & Mem).
assert(Visit:reached payload_header_body s limit_store_tail pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(sponge_block_table_frame s pre hp hp Table (N.le_refl _)).
- exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End QfR.

Module Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import QgV QdF.

Import Qfh Qc9 Qlx.
Definition copy_header_mark (p:prog 64):=match p with Seq(panLang.Store a _) _=>bool_decide(fixed_offset(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:
forallb(excluded_entry copy_header_mark writer_family)(functions guestAst)=true /\
check_marks [] payload_header_body=true /\writes_other_heap payload_header_body=true /\
excludes_site mem_init_mark after_memory_init payload_header_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma header_copy_heap_floor {F}(s pre:state 64 F)low:
code s=guest_table ->allocated_through low(globals s) ->reached payload_header_body s limit_store_tail pre ->
allocated_through low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T & Marks & Pure & No);destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor payload_header_body s low C _ copy_header_mark T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
Qed.
End Qfo.

Module QfO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import Qc9.
Definition header_entry_mark (p:prog 64):=match p with
|Dec x One _ (Dec y One _ (DecCall h One f _ _)) =>
bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc")
|_=>false end.
Example early_header_exclusion:forallb(excluded_entry header_entry_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_payload_header {F} a b(s u:state 64 F):code s=guest_table ->excludes_site header_entry_mark early_calls a=true ->
reached(Seq a b)s payload_header_body u ->exists t,evaluate(a,s)=(None,t) /\reached b t payload_header_body u.
Proof.
intros C Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem payload_header_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached QG.entry_call s payload_header_body u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x payload_header_body u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_payload_header first_initializer _ entry u C eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_payload_header sha_start _ a u Ca eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_payload_header sponge_start _ b u Cb eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End QfO.

Module QbBz.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7.
Import Qc9 QJ Qaag QaL QQ Qaa Qaj QaM QY Qa2G Qa5.
Import Qfh QadT Qa8 Qa1 QbU QJI.
Import QaK6 Qbi8 Qci Qad Qae QaN.
Import Qb0A QayT Qbi9 QcN Qap Qbb Qdd Qah Qab.


Import Qlo QaI Qlx Qcy Qbe7 Qba.
Fixpoint length_binding(p:prog 64):prog 64:=match p with
|Seq _ q|Dec _ _ _ q=>length_binding q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else length_binding q
|_=>panLang.Skip end.
Definition header_length_binding:=Eval cbn[length_binding limit_store_tail]in length_binding limit_store_tail.
Definition header_length_prefix p:=forall F(s t:state 64 F) ret hdr,
mapped s ->has_word s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->allocated_through(w2n hdr)(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s header_length_binding u /\evaluate(header_length_binding,u)=(Some(panSem.Return ret),last) /\
has_word u(strlit "h")hdr /\allocated_through(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma header_length_done:header_length_prefix header_length_binding.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma header_length_store a v q off:fixed_offset(strlit "h")a=Some off ->off<248 ->header_length_prefix q ->header_length_prefix(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(returning_sequence (panLang.Store a v) q s t ret eq_refl E)as(z & W & Run).
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(More F z t ret hdr (mapped_preserved _ _ _ _ W M) ltac:(unfold has_word;rewrite L;exact H) Fit ltac:(rewrite G;exact Floor) Run)as(u & last & At & End & Hu & Credit & Keep).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(header_store_frame a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma header_length_decl k sh e q:k<>strlit "h" ->header_length_prefix q ->header_length_prefix(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(v & last & _ & _ & At & Run).
destruct(More F (set_var k v s) last ret hdr M (bind_other s k v _ hdr Ne H) Fit Floor Run)as(z & fin & Site & End & Hz & Credit & Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma header_length_alloc k n q:k<>strlit "h" ->n<dimword 64 ->header_length_prefix q ->
header_length_prefix(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit (hp & Hp & Low & Hi) E.
destruct(reached_literal_allocation s s t _ k q n hp ret M Hp Hi Small (reached_root _ _) E)
as(b & last & At & Mb & L & Mem & G & Space & Lim & Run).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists(heap_next hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z & fin & Site & End & Hz & Cz & Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma header_length_zero_alloc name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->header_length_prefix q ->
header_length_prefix(DecCall(strlit name) One(strlit "alloc")[panLang.Const(n2w n)](Seq(dynamic_clear(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit (hp & Hp & Low & Hi) E.
destruct(reached_literal_allocation s s t _ (strlit name) _ n hp ret M Hp Hi ltac:(lia) (reached_root _ _) E)
as(b & last & At & Mb & L & Mem & G & Space & Lim & Run).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:has_word b(strlit name)hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(returning_sequence (dynamic_clear(loc name)(panLang.Const(n2w n))) q b last ret eq_refl Run)as(z & Clear & Tail).
destruct(dynamic_clear_range b z (loc name)(panLang.Const(n2w n)) hp n (proj1 Mb) K eq_refl Small ltac:(pose proof(w2n_lt(heap_next hp(n2w n)));lia) Clear)as(Lz & Gz & Same).
assert(Credit:allocated_through(w2n hdr)(globals z))by(exists(heap_next hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr (mapped_preserved _ _ _ _ Clear Mb) ltac:(unfold has_word;rewrite Lz;exact Hb) Fit Credit Tail)as(u & fin & Site & End & Hz & Cz & Keep).
exists u,fin;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell (or_introl Enough)),Mem;reflexivity.
Qed.
Theorem metadata_to_length:header_length_prefix limit_store_tail.
Proof.
unfold limit_store_tail,Qc9.copy_tail;cbn[marked_tail prefix_target payload_header_body function_body guestFn_payload_header body].
repeat first[exact header_length_done|eapply header_length_store;[reflexivity|vm_compute;reflexivity|]|apply header_length_decl;[discriminate|]|
apply header_length_zero_alloc;[discriminate|vm_compute;reflexivity|]|apply header_length_alloc;[discriminate|vm_compute;reflexivity|]].
Qed.
End QbBz.

Module Qb77.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Import QGn QUa Qci QaM2.
Lemma header_byte_write {F}(s z:state 64 F) src size vs pc ls sh val p:
mapped s ->has_word s(strlit "p")p ->w2n p+128<dimword 64 ->
(forall v,eval s size=Some v ->exists w,v=ValWord w) ->
OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->
lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists k,1<=k /\w2n p+k<=string_frontier p /\val=ValWord(n2w k) /\globals z=globals s /\
forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s src) as[source|] in Args;[|discriminate Args];destruct(eval s size) as[v|] eqn:V in Args;[injection Args as <-|discriminate Args].
destruct(Word v V) as(n & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word entry(strlit "n")n) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(completed_bytes_output entry z _ n val M D N Room Run) as(k & Lo & Hi & Val & G & W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition header_byte_field src size:=width_call(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma header_bytes_cursor {F} src size cap:
(forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->
heapEnd+31<=cap ->cap+128<dimword 64 ->
@anchored_cursor F (Seq(header_byte_field src size)cursor_advance) cap (cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(seq_done _ _ _ _ E) as(u & B & A).
destruct(width_call_result _ _ _ _ B) as(vs & pc & ls & sh & val & z & Args & L & Run & ->).
destruct(header_byte_write s z src size vs pc ls sh val p M P ltac:(lia) (Word s) Args L Run) as(k & Lo & End & -> & G & W).
destruct(advance_by_width s z t p k P A) as(Q & Gt & Mt);unfold string_frontier in End.
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma header_scalar_cursor {F} e cap:cap+56<dimword 64 ->
@anchored_cursor F (Seq(width_call(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(anchored_scalar e cap Fit s t base top p M P Pos Hp Range).
destruct(seq_done _ _ _ _ E) as(u & Call & Step);rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(put_scalar e,s)=evaluate(width_call(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold put_scalar,width_call;rewrite (evaluate_eqn(panLang.Call _ (strlit "tx_put_u256") _)),(evaluate_eqn(panLang.Call _ (strlit "rlp_put_u256") _));cbn [evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _) as[vs|];[|reflexivity];cbn [option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP guest_table(strlit "rlp_put_u256")=FLOOKUP guest_table(strlit "tx_put_u256")) by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
Qed.
End Qb77.

Module Qc8M.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Definition header_final_fields:=match declaration_named(strlit "payload_len")(function_body guestFn_encode_header) with
| Some p=>p|None=>Skip end.
Lemma header_payload_prefix_frame {F} (s t:state 64 F) (base:word 64) ret:
code s=guest_table ->has_word s(strlit "buf")base ->w2n base+20<dimword 64 ->
evaluate(header_final_fields,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros C B Fit E;destruct(returned_decl _ _ _ _ _ _ _ E) as (val & u & Sub & Run & ->).
destruct(op_returns_word _ _ _ _ Sub) as (len & ->).
set(s1:=set_var(strlit "payload_len")(ValWord len)s) in *.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & h & z & last & Args & Look & Measure & Next & ->).
cbn [OPT_MMAP eval] in Args;unfold s1 in Args;cbn [set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
change(code s1) with (code s) in Look;rewrite C in Look.
pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s1)) z _ C Measure) as Data.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z len h C L Measure) as (width & Small & ->).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (start & final & V & Tail & ->).
unfold s1 in V;cbn [eval loc OPT_MMAP set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as <-;rewrite(proj1 WORD_ADD_0) in Tail.
set(dst:=(base+n2w 9-n2w width)%w).
assert(B10:w2n(base+n2w 9)%w=w2n base+9) by (apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width) by (unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
lazymatch type of Tail with evaluate(_,?st)=_=>set(at_start:=st) in * end.
assert(S:has_word at_start(strlit "start")dst) by (unfold at_start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Call(Some(None,None))(strlit "rlp_encode_list_header")[loc "start";loc "payload_len"]) _ _ _ _ eq_refl Tail) as (a & Call & After).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (args & hd & hs & sh & rv & done_ & A & Look & Header & _ & ->).
cbn [OPT_MMAP loc eval] in A;rewrite S in A;destruct(FLOOKUP(locals at_start)(strlit "payload_len")) as [v|] in A;[injection A as <-|discriminate A].
assert(Ca:code at_start=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
assert(Fh:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Ca,Fh in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(he:=st) in * end.
assert(D:has_word he(strlit "dst")dst) by (unfold he,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header he done_ dst rv Ca D ltac:(lia) Header) as (k & _ & _ & Gh & Mem).
rewrite evaluate_eqn in After;cbn [evaluate_body] in After.
destruct(eval (set_locals(locals at_start)done_) _) as [res|] in After;[|discriminate After];destruct(_ <=? _) in After;[injection After as _ <-|discriminate After].
split;[exact(eq_trans Gh (f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst) by lia.
exact(eq_trans(Mem addr (or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qc8M.

Module QchE.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Import QGn QUa Qci QaM2.
Import Qb77 Qc8M.
Definition header_tail_frame {F} cmd cap:=forall (s t:state 64 F) (base top p:word 64) ret,
mapped s ->has_word s(strlit "buf")base ->has_word s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma header_prepend_frame {F} head tail a b:@cannot_return F head ->(forall (s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) ->
@anchored_cursor F head a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq head tail) a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(seq_return_after _ _ _ _ _ No E) as (u & H & End).
destruct(Head s u base top p M P Pos Hp Range H) as (q & Q & B & G & Mem).
assert(Bu:has_word u(strlit "buf")base) by (unfold has_word;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret (mapped_preserved _ _ _ _ H M) Bu Q ltac:(lia) ltac:(rewrite G;exact Hp) Range End) as (Gt & K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma header_prepend_field {F} head tail a b:@cannot_return F head ->framed(strlit "buf")head=true ->
@anchored_cursor F head a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq head tail) a.
Proof. intros No Fr;apply header_prepend_frame;[exact No|intros s t E;exact(framed_sound _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma header_prepend_ordinary {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true ->
@anchored_cursor F head a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq head tail) a.
Proof. intros Fh;apply header_prepend_field;intros s t v E;exact(falls_through_sound _ Fh _ _ _ E). Qed.
Lemma header_prepend_pair {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true ->
@anchored_cursor F (Seq call cursor_advance) a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq call(Seq cursor_advance tail)) a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite sequence_assoc_eval in E.
eapply(header_prepend_ordinary (Seq call cursor_advance) tail a b);[cbn [falls_through];rewrite Fall;reflexivity|cbn [framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition after_first_header_field:=match function_body guestFn_encode_header with
|DecCall _ _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(scalar_load_word _ _ _ Read)|injection Read as <-;eexists;reflexivity].
Local Ltac header_pair:=first[apply header_bytes_cursor;[header_size|vm_compute;discriminate || reflexivity|vm_compute;reflexivity]|
apply anchored_word;vm_compute;reflexivity|apply header_scalar_cursor;vm_compute;reflexivity].
Theorem header_field_tail {F}:@header_tail_frame F after_first_header_field (heapEnd+40).
Proof.
unfold after_first_header_field;cbv beta iota zeta delta [function_body guestFn_encode_header body].
repeat lazymatch goal with |-header_tail_frame (Seq (Call _ ?f ?args)(Seq _ _)) _=>
eapply(header_prepend_pair (Call _ f args));[reflexivity|reflexivity|header_pair|] end.
eapply header_prepend_ordinary;[reflexivity|reflexivity| |].
- eapply anchored_optional;[shelve|eapply anchored_pair_then;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(header_payload_prefix_frame s t base ret (proj1 M) Buf);[change(w2n heap_limit) with 2952790016 in Range;change(dimword 64) with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate || reflexivity.
Qed.
End QchE.

Module Qayp.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Import QGn QUa Qci QaM2.
Import Qb77 QchE Q3b Qad QgO QbP.
Theorem header_encoding_frame {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 1024))) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Alloc & Run & ->).
cbn [OPT_MMAP eval] in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 1024) v (proj1 M) eq_refl Alloc) as(base & At & Room & Limit & -> & Mem & Glob) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;unfold heap_ptr_at in Ptr;rewrite Ptr in At;injection At as <-.
set(top:=heap_next hp(n2w 1024)) in *;specialize(Room Ok);change(w2n hp+1024<=w2n top) in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en) in * end.
assert(Buf:has_word buf(strlit "buf")hp) by(unfold buf,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run) as(p & u & V & Bind & ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p) in V.
rewrite(increment_eval buf (strlit "buf")hp (n2w 9) Buf) in V;injection V as <-.
set(p:=(hp+n2w 9)%w) in *;set(first:=set_var(strlit "p")(ValWord p)buf) in *.
assert(P:has_word first(strlit "p")p) by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first) by(exact(mapped_preserved _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9) by(unfold p;apply frame_slot_offset;pose proof(w2n_lt top);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(args & fn & params & sh & val & mid & done_ & A & Look & Byte & Body & ->).
destruct(header_byte_write first mid _ (panLang.Const(n2w 32)) args fn params sh val p Mf P ltac:(change(w2n heap_limit) with 2952790016 in Ok;change(dimword 64) with 18446744073709551616;lia)
ltac:(intros x [= <-];eexists;reflexivity) A Look Byte) as(k & Lo & End & -> & G & Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en) in * end.
destruct(returning_sequence cursor_advance after_first_header_field width done_ ret eq_refl Body) as(next & Advance & R).
destruct(advance_by_width first mid next p k P Advance) as(Q & Gn & Mn).
assert(Bn:has_word next(strlit "buf")hp).
{ unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s |+ (strlit "heap_ptr",ValWord top)) by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next) by(exact(mapped_preserved _ width _ _ Advance (mapped_preserved _ _ _ _ Byte Mf))).
assert(Space:w2n heap_limit+512<heapEnd /\heapEnd+512<dimword 64) by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40) by(unfold string_frontier in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
destruct(header_field_tail next done_ hp top _ ret Mnxt Bn Q ltac:(lia) ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity) ltac:(lia) R) as(Gt & W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
Qed.
End Qayp.

Module QbxX.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Import QGn QUa Qci QaM2.
Import Qb77 QchE Q3b Qad QgO QbP.
Import alignment.
Import Qao Qayp QadT QbU QeE QZE QaG QcX Qj6 QEB Qa1.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].

Import Qbp Qgt Qag.
Definition length_reads:=match function_body guestFn_block_rlp_length with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)length_reads=true.
Proof. vm_compute;reflexivity. Qed.
Theorem block_rlp_length_frame {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark H Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & enc & ps & sh & v & mid & end_ & _ & Find & Encode & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_header")=Some([(strlit "h",One)],(function_body guestFn_encode_header,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body marked _ _ _ _ _ _ _ _ (proj1 M) Fn Find) as ->.
destruct(header_encoding_frame (set_locals ps(dec_clock marked)) mid hp v M H Cap Encode) as(G & W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])length_reads,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) length_reads entry end_ ret eq_refl Tail)as(r & Release & End).
assert(C:code entry=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:has_word entry(strlit "mark")hp)by(unfold entry,marked,has_word;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect entry r hp C Mark Release)as(_ & Mem & Gr).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) length_reads length_reads_checked r end_ _ (eq_trans(evaluate_code_invariant _ _ _ _ Release)C) End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End QbxX.

Module Qfx.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaL QaB Qat Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma binding_returns_to_frame {F} root (start s t:state 64 F) key sh f args q ret:
reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros At Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma direct_return_frame {F}(s t:state 64 F) e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->state_frame t=state_frame s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_ <=? 32);[intros[= _ <-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma unary_forward_return {F} root (start s t:state 64 F) key sh f arg p val psh ret:
reached root start (DecCall key sh f [Var Local arg](panLang.Return(Var Local key)))s ->
FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->has_word s arg val ->
evaluate(DecCall key sh f [Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->
exists en fin v,reached root start p en /\has_word en(strlit "addr")val /\state_frame en=state_frame s /\
evaluate(p,en)=(Some(panSem.Return v),fin) /\state_frame t=state_frame fin.
Proof.
intros At Decl K Run;destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & A & L & Visit & Body & _ & End & Exit).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in K;rewrite K in A;injection A as <-.
unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(direct_return_frame _ _ _ _ End);reflexivity.
Qed.
End Qfx.

Module Qaxo.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe4 QblV Qbe0 Qkp QV6 QJ Qbs Qa5 QZ Qcs QaZ.
Import QblW QbgU Qbor Qae QaM.
Import Qbrc QarY Qbda Qa9O QjD QaB QbQ QgB QbiQ Qat.
Import Qbuw.
Import QbxO Qj5 QacJ QgY Qau QaT Q2C QaA QlC Qng Qag.
Import Qb4 Qcp QbBw.
Import QGn QUa Qci QaM2.
Import Qb77 QchE Q3b Qad QgO QbP.
Import alignment.
Import Qao Qayp QadT QbU QeE QZE QaG QcX Qj6 QEB Qa1.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem returning_header_hash {F}(s t:state 64 F) hp st pad frontier out ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\forall frame,owned_below frame hp ->hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap (St & Pad & As & Ap & Gap & Room) Out Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark H Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & enc & ps & sh & v & mid & end_ & _ & Find & Encode & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_header")=Some([(strlit "h",One)],(function_body guestFn_encode_header,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body marked _ _ _ _ _ _ _ _ (proj1 M) Fn Find) as ->.
destruct(header_encoding_frame (set_locals ps(dec_clock marked)) mid hp v M H Cap Encode) as(G & W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(returning_sequence digest_header_call _ entry end_ ret eq_refl Tail) as(u & Hash & Done).
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ u end_ ret eq_refl Done) as(r & Release & Exit).
assert(C:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st)) by(change(globals entry) with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad)) by(change(globals entry) with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:has_word entry(strlit "out")out) by(unfold has_word,entry,marked;cbn [locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word u(strlit "mark")hp) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));unfold entry,marked;cbn [locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect u r hp (eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) Mark Release) as(_ & Mem & Gr).
apply returned_empty_locals in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(hash_call_length_operand entry u _ _ _ C Hash) as(n & Len).
change(holds frame(memory r));rewrite Mem.
eapply(word_keccak_call_frame entry u (encoded_part 0)(encoded_part 1)(loc "out") st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(frame_below frame hp (memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End Qaxo.

Module QfD.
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
Import QN QT QU QQ QaQA Qa5u QaVi QaIp QcR Qbdb QaM QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Q6s QjB QbV QdS QaW Qcs QaA QcD QZ Qat.
Import Qt7.
Import Qc9 QJ Qaag QaL QQ Qaa Qaj QaM QY Qa2G Qa5.
Import Qfh QadT Qa8 Qa1 QbU QJI.
Import QaK6 Qbi8 Qci Qad Qae QaN.
Import Qb0A QayT Qbi9 QcN Qap Qbb Qdd Qah Qab.


Import Qlo QaI Qlx Qcy Qbe7 Qba.

Import asm.
Import QbBz QbxX Qfo Qfx Qbn Qao Qcv Qhk Qaxo.
Local Opaque guestAst guest_table evaluate.
Definition indexed_transactions:=match header_length_binding with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard (Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:header_length_binding=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F) size ret:
has_word s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608 /\reached(Seq reject_size indexed_transactions)s indexed_transactions s /\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _) s)in E;cbn[evaluate_body]in E;rewrite G in E.
change (match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s) with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite (evaluate_eqn(Raise _ _)s) in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_ && _)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _) s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem block_table_at_indexed_transactions {F}(s t:state 64 F) hp ret:
mapped s ->has_word s(strlit "h")hp ->w2n hp<=w2n heap_limit ->sponge_block_table s hp ->allocated_through(w2n hp)(globals s) ->
evaluate(limit_store_tail,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached limit_store_tail s indexed_transactions u /\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
has_word u(strlit "bl")size /\w2n size<=8388608 /\allocated_through(w2n hp)(globals u) /\sponge_block_table u hp.
Proof.
intros M H Hi R Credit E.
destruct(metadata_to_length F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Credit E)
as(en & end_ & Site & Body & Hh & (base & Hp & Floor & Fit) & Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")after_init_name limit_store_tail=true)by(vm_compute;reflexivity).
assert(Re:sponge_block_table en hp).
{ apply(sponge_block_table_frame s en hp hp R (N.le_refl _));[exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ en (proj1 M) Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Body)as(vs & p & ls & rt & v & mid & last & Args & L & In & Call & Post & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(shaped_one v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(block_rlp_length_frame st mid base _ Me Hp Fit Call)as(Ptr & Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(K:has_word u(strlit "bl")size)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap & Step & Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(sponge_block_table_frame en u hp hp Re (N.le_refl _)).
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ u (proj1 M) Key Post)),(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ en (proj1 M) Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End QfD.

Module Qfq.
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
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import Qae9 Qau QaA QJI.
Definition header_trie_args: list(exp 64):=[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")].
Definition after_header_trie:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie.
Proof. reflexivity. Qed.
End Qfq.

Module Qc8N.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QaZ QQ QLZ Qbda Qa8 QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Definition withdrawal_fields (validator address amount:exp 64) :=
Seq (emit_word validator) (Seq (Seq (put_fixed_bytes address 20) cursor_advance) (emit_word amount)).

Theorem withdrawal_fields_range {F} (s t:state 64 F) p validator address amount:
mapped s -> has_word s(strlit "p")p -> w2n p+160<dimword 64 ->
evaluate(withdrawal_fields validator address amount,s)=(None,t) ->
exists n,23<=n<=39 /\ has_word t(strlit "p")(p+n2w n)%w /\
globals t=globals s /\ unchanged_around_bytes s t (w2n p) n.
Proof.
intros M P Room E.
destruct(seq_done _ _ _ _ E) as (u & First & Rest).
destruct(seq_done _ _ _ _ Rest) as (v & Address & Amount).
destruct(seq_done _ _ _ _ Address) as (z & Call & Advance).
destruct(word_emission_range _ _ _ _ (proj1 M) P ltac:(lia) First)
as (a & A & Pu & Gu & Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a) by (apply frame_slot_offset;lia).
pose proof(mapped_preserved _ _ _ _ First M) as M1.
destruct(fixed_bytes_advance _ _ _ _ _ 20 M1 Pu ltac:(lia) ltac:(rewrite U;lia) Call Advance)
as (Pv & _ & Gv & Mv & _).
change(has_word v(strlit "p")((p+n2w a)+n2w 21)%w) in Pv.
change(unchanged_around_bytes u v (w2n(p+n2w a)%w) 21) in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21) by (rewrite frame_slot_offset by (rewrite U;lia);lia).
pose proof(mapped_preserved _ _ _ _ Address M1) as M2.
destruct(word_emission_range _ _ _ _ (proj1 M2) Pv ltac:(rewrite V;lia) Amount)
as (b & B & Pt & Gt & Mt).
exists(a+21+b);split;[lia|split].
- rewrite <- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by (rewrite V;lia);rewrite Mv by (rewrite U;lia);apply Mu;lia].
Qed.
End Qc8N.

Module QQs.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import QaM.
Import Ast.
Import QN QT QU QaA QQ Qa8 QLZ QL0 Qbda Qc8N.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition withdrawal_after_index :=
match function_body guestFn_encode_withdrawal_rlp with
| DecCall _ _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ rest))) => rest
| _ => Skip end.
Definition withdrawal_finish :=
match withdrawal_after_index with
| Seq _ (Seq _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))) => tail
| _ => Skip end.

Lemma normal_seq_join {F} (s u t:state 64 F) a b:
evaluate(a,s)=(None,u) -> evaluate(b,u)=(None,t) -> evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem withdrawal_reaches_finish {F} (s t:state 64 F) p ret:
mapped s -> has_word s(strlit "p")p -> w2n p+160<dimword 64 ->
evaluate(withdrawal_after_index,s)=(Some(panSem.Return ret),t) ->
exists u n, evaluate(withdrawal_finish,u)=(Some(panSem.Return ret),t) /\
mapped u /\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\
23<=n<=39 /\ has_word u(strlit "p")(p+n2w n)%w /\
globals u=globals s /\ unchanged_around_bytes s u (w2n p) n.
Proof.
intros M P Room Run.
cbv [withdrawal_after_index function_body guestFn_encode_withdrawal_rlp body] in Run.
do 6 (lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_ => let a:=fresh "head" in let h:=fresh "Step" in destruct(returning_sequence p q st t ret eq_refl Run) as (a & h & Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _ [_;?validator],_)=_ =>
lazymatch type of Step1 with evaluate(Call _ _ [_;?addr;_],_)=_ =>
lazymatch type of Step3 with evaluate(Call _ _ [_;?amount],_)=_ =>
assert(Fields:evaluate(withdrawal_fields validator addr amount,s)=(None,head4)) by
(unfold withdrawal_fields,emit_word;repeat first [eassumption|eapply normal_seq_join]);
destruct(withdrawal_fields_range _ _ _ _ _ _ M P Room Fields) as (n & B);
exists head4,n;split;[exact Run|split;[exact(mapped_preserved _ _ _ _ Fields M)|split;[exact(framed_sound (strlit "buf") (withdrawal_fields validator addr amount) eq_refl _ _ _ Fields Logic.I)|exact B]]]
end end end.
Qed.
End QQs.

Module QDd.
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
Import QN QQ Qat Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB.
Lemma normal_allocate_binding {F}(s t:state 64 F) key e tail (size hp:word 64):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s e=Some(ValWord size) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp size) /\w2n hp+w2n size<=w2n(heap_next hp size) /\w2n(heap_next hp size)<=w2n heap_limit /\
evaluate(tail,b)=(None,fin) /\memory t=memory fin /\globals t=globals fin /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp size)) /\t=leave_local s fin key.
Proof.
intros M H Fit V E;destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z size val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body (conj eq_refl (conj eq_refl (conj Gl eq_refl)))))).
Qed.
End QDd.

Module Qa0i.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QwC Qa1 Q4P QcP Qha Qau Qcp Qkc QdD.
Definition request_bytes:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition request_blob_copy:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";request_bytes].

Theorem request_blob_copy_range {F}(s t:state 64 F) blob len:
mapped s ->has_word s(strlit "blob")blob ->eval s request_bytes=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate(request_blob_copy,s)=(None,t) ->
w2n len<=heapEnd+31 /\locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1) by(apply frame_slot_offset;change scratchStart with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w)) by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ copy_globals_env request_blob_copy eq_refl s t _ (proj1 M) Run)).
assert(L:locals t=locals s)by(exact(discard_call_locals _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";request_bytes]=Some vs) in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|] in Args;[injection Args as <-|discriminate].
rewrite(proj1 M)in Look;destruct(lookup_copy_parameters _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(memcpy_unsigned_limit en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite <-Pos;apply(QdD.copy_call_range s t (Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p") request_bytes (blob+n2w 1)%w (w2n len) (proj1 M) A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31) with 33806089735 in Bound;change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qa0i.

Module QcKv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU QaB QaZ.
Open Scope N_scope.
Local Opaque evaluate.

Definition combine_ceiling (f:N->N->N)(x y:option N):option N:=
match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.

 
Fixpoint counter_ceiling (key:mlstring)(p:prog 64):option N:=
match p with
| Seq a b=>combine_ceiling N.add (counter_ceiling key a)(counter_ceiling key b)
| If _ a b=>combine_ceiling N.max (counter_ceiling key a)(counter_ceiling key b)
| Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key) then None else counter_ceiling key q
| _=>counter_effect key p
end.
End QcKv.

Module Qb0B.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QcKv QcR QaM.
Definition request_array_body:=match function_body guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition request_array_loop:=match request_array_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Definition request_array_row:=match request_array_loop with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")request_array_row=Some 1 /\counter_effect(strlit "i")request_array_row=Some 1.
Proof. vm_compute;auto. Qed.
End Qb0B.

Module QaYY.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb0B Qa0i QaI QaC QaZ.
Definition request_blob_branch:=match request_array_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ (Seq (If _ yes _) _)))))))=>yes|_=>Skip end.
Definition request_blob_body:=match request_blob_branch with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition request_blob_publish:=match request_blob_body with Seq _ (Seq _ b)=>b|_=>Skip end.
Definition request_blob_space:exp 64:=Op asm.Add[request_bytes;Const(n2w 8)].
Example request_blob_shape:request_blob_branch=DecCall(strlit "blob")One(strlit "alloc")[request_blob_space]request_blob_body /\
request_blob_body=Seq(StoreByte(loc "blob")(loc "i"))(Seq request_blob_copy request_blob_publish).
Proof. split;reflexivity. Qed.

Lemma request_bytes_locals {F}(s t:state 64 F):locals t=locals s ->eval t request_bytes=eval s request_bytes.
Proof. intros L;unfold request_bytes;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma request_bytes_resume {F}(s t:state 64 F)buf:
locals t=locals s |+(strlit "blob",ValWord buf) ->eval t request_bytes=eval s request_bytes.
Proof. intros L;unfold request_bytes;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.

Theorem request_blob_published {F}(s t:state 64 F)base n blob bytes:
has_word s(strlit "arr")base ->has_word s(strlit "n")n ->has_word s(strlit "blob")blob ->
eval s request_bytes=Some(ValWord bytes) ->evaluate(request_blob_publish,s)=(None,t) ->
let slot:=(base+n*n2w 16)%w in
locals t=locals s |+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s /\
memory t slot=Word blob /\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(seq_done _ _ _ _ Run)as(u & A & Rest);destruct(seq_done _ _ _ _ Rest)as(v & B & Adv).
destruct(store_keeps_bindings _ _ _ _ A)as(Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B)as(Lv & Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_ =>
assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(stored_word _ _ _ (loc "blob") _ _ D Blob A)as(_ & Wa & Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_ =>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u request_bytes=Some(ValWord bytes))by(rewrite(request_bytes_locals s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[request_bytes;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w)) by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(stored_word _ _ _ _ _ _ D' V B)as(_ & Wb & Fb).
assert(Ne:slot<>(slot+n2w 8)%w) by(intro Eq;apply(f_equal(fun x=>(x-slot)%w)) in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(assignment_state _ _ _ _ Adv)as(val & Inc & ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as <-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaYY.

Module QctI.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import QDd Qa0i QaYY Qae Qad QaB QaZ.
Theorem active_request_blob {F}(s t:state 64 F) hp base n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "arr")base ->has_word s(strlit "n")n ->
evaluate(request_blob_branch,s)=(None,t) ->
exists len next,let slot:=(base+n*n2w 16)%w in
w2n hp+w2n len+8<=w2n next /\w2n next<=w2n heap_limit /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
has_word t(strlit "n")(n+n2w 1)%w /\memory t slot=Word hp /\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s request_bytes=Some(ValWord len)).
{ destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & _).
change(OPT_MMAP(eval s)[Op asm.Add[request_bytes;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s request_bytes)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len & Bytes).
assert(A:eval s request_blob_space=Some(ValWord(len+n2w 8)%w))by(unfold request_blob_space;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(normal_allocate_binding s t (strlit "blob") request_blob_space request_blob_body _ hp M H Cap A E)
as(b & fin & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb & Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(seq_done _ _ _ _ Body)as(u & Tag & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & Copy & Pub).
assert(Blob:has_word b(strlit "blob")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (loc "blob")(loc "i") b u hp (w2n hp) 1 Blob ltac:(lia) Tag)as(Lu & Gu & Bu).
assert(Bu':has_word u(strlit "blob")hp)by(unfold has_word;rewrite Lu;exact Blob).
assert(U:eval u request_bytes=Some(ValWord len))by(rewrite(request_bytes_locals b u Lu),(request_bytes_resume s b hp Lb);exact Bytes).
destruct(request_blob_copy_range u v hp len (mapped_preserved _ _ _ _ Tag Mb) Bu' U Cap Copy)as(Small & Lv & Gv & W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply frame_slot_offset;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:has_word v(strlit "blob")hp)by(unfold has_word;rewrite Lv;exact Bu').
assert(Av:has_word v(strlit "arr")base)by(unfold has_word;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:has_word v(strlit "n")n)by(unfold has_word;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(request_blob_published v fin base n hp len Av Nv Bv ltac:(rewrite(request_bytes_locals u v Lv);exact U) Pub)
as(Lf & Gf & C0 & C8 & Keep).
exists len,(heap_next hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply leave_word;[discriminate|unfold has_word;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End QctI.

Module QcKw.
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
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQs Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QctI Qb0B QaYY QaB QaZ Qag Qcc QaM QQs Qba.
Definition request_width_selection:=match request_array_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d))
|_=>Skip end.
Definition choose_request_blob:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))request_blob_branch Skip.
Theorem request_row_choice {F}(s t:state 64 F) base n:
mapped s ->has_word s(strlit "arr")base ->has_word s(strlit "n")n ->evaluate(request_array_row,s)=(None,t) ->
exists b v:state 64 F,mapped b /\memory b=memory s /\globals b=globals s /\has_word b(strlit "arr")base /\has_word b(strlit "n")n /\
evaluate(choose_request_blob,b)=(None,v) /\memory t=memory v /\globals t=globals v /\
(forall x,has_word v(strlit "n")x ->has_word t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(normal_decl _ _ _ _ _ _ Run)as(x & u & _ & Next & ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(seq_done _ _ _ _ Run)as(u & a & Next);clear Run;rename Next into Run).
destruct(seq_done _ _ _ _ Run)as(v & Choose & Inc).
assert(Width:evaluate(request_width_selection,entry)=(None,phase2)) by(unfold request_width_selection;repeat first[eassumption|eapply normal_seq_join]).
pose proof(read_only_sound no_reads no_reads_sound request_width_selection eq_refl entry phase2 None (proj1 M) Width)as Data.
destruct(assignment_state _ _ _ _ Inc)as(x & _ & ->).
exists phase2,v;split;[exact(mapped_preserved _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold has_word;rewrite(framed_sound (strlit "arr")request_width_selection eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold has_word;rewrite(framed_sound (strlit "n")request_width_selection eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply leave_word;[discriminate|]);apply bind_other;[discriminate|exact W].
Qed.
End QcKw.

Module QDP.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm Qao.
Import QcJ QxL Qap QbU.
Import QgV QtF Qjl Qne.
Import QbBx.
Import QdF.
Example block_index_workspace_checks:
List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry block_allocation_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_block_index_workspace {F} a b(s u:state 64 F)p:code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark before_database_calls a=true ->
block_allocation_mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 block_index_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem block_index_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->block_allocation_mark p=true ->reached QG.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_block_index_workspace first_initializer _ entry u p (proj1 M0) eq_refl eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_block_index_workspace sha_start _ a u p (proj1 Ma) eq_refl eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_block_index_workspace sponge_start _ b u p (proj1 Mb) eq_refl eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_block_index_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_block_index_workspace mpt_start _ d u p (proj1 Md) eq_refl eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable block_allocation_mark (proj2 block_index_workspace_checks) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End QDP.

Module Qx4.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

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

Import QiK QjN.

Import Qkg Qkh.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qej Qam Qe4.
Import QcQ Qdt QbH.
Import QkR Qdw QiT QfW Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qlk QmO QkO Qj1.
Import Qrb Qbx QjB Qqh Qi7.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qps Qb8 Qwu Qg2.
Import Qa3 Qoc QY.
Import QwJ QwK.
Import QwO Qbu Qb7 Qwq Qem QaL QbU Qax QbV.

Import Qwl Qdd QdF Qbb Qap Qab QcI QaN.
Import QdZ QDP QcJ.
Theorem state_init_after_index_workspace {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists key bs,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_index_workspace start u block_creation M Base eq_refl Visit)as(key & Startup & _ & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qx4.

Module QCH.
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
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import Qx4 QcJ.
Theorem block_index_order_in_attempt input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
exists key bs,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_after_index_workspace start _ _ _ M (declaration_base _ _ _ D) E Run)as(key & bs & Key & Bs & Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ (proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init) To));exact Bs.
Qed.
End QCH.

Module Qavt.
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
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdd.
Import Qx4 QcJ.
Import QCH QPX QafN.
Definition index_key_writer_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition outside_header_index f:=safe_before_init f &&negb(bool_decide(f=strlit "build_mpt_indexed" \/ f=strlit "payload_header")).
Example index_row_after_init_checks:
forallb(cut_entry tail_marker index_key_writer_site outside_header_index)(functions guestAst)=true /\
before_cut tail_marker index_key_writer_site outside_header_index QG.entry_call=true /\
before_cut tail_marker index_key_writer_site outside_header_index trie_row=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem indexed_row_key_below_block input ctxt s0 k row:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start trie_row row ->
exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Seen)as(q & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st trie_row row D Reach Sub)as(key & bs & K & B & Low).
destruct(installed_index_workspace start row trie_row M (declaration_base _ _ _ D) eq_refl Seen)as(actual & A & Here & _).
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as <-.
exists actual,bs;auto.
Qed.
End Qavt.

Module Qb78.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QvX QaT QdD Qes QcP QaA Qha.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match function_body guestFn_mpt_root with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v & last & Read & Tail & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Cell & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-.
rewrite Root in Cell;injection Cell as <-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in *.
assert(K:has_word entry(strlit "root")(n2w 0))by(unfold has_word,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy (panLang.Return(panLang.Const(n2w 0))),entry) with |(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy (panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(returning_sequence empty_digest_copy (panLang.Return(panLang.Const(n2w 0))) entry z ret eq_refl Done)as(u & Copy & End).
destruct(encoding_return u z (panLang.Const(n2w 0))(n2w 0) ret eq_refl End)as(-> & ->).
assert(D:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(QdD.copy_call_range entry u (Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32)) dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Qha.globals_check_sound _ copy_globals_env empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End Qb78.

Module QaLP.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN QvX QaT QdD Qes QcP QaA Qha.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qb78.
Definition empty_digest_copy:=Qb78.empty_digest_copy.
Definition nonempty_root_hash:=Qb78.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(Qb78.empty_index_root_around s t handle dst ret). Qed.
Theorem empty_index_root_frame {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G & Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End QaLP.

Module QaK7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QcN Qap.
Open Scope N_scope.
Section Frame.
Context (track:bool).
Definition index_table_frame {F}(s:state 64 F)(hp:word 64):=if track then sponge_block_table s hp else True.
Lemma transport_index_table_frame {F}(s t:state 64 F)(hp next:word 64):
index_table_frame s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->index_table_frame t next.
Proof.
unfold index_table_frame;destruct track;[apply sponge_block_table_frame|auto].
Qed.
End Frame.
End QaK7.

Module QcKx.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import QaSx QaC QpJ QbFz.
Import QcN Q93.
Lemma framed_pool_node_table_frame (track:bool) {F}(s t:state 64 F) h hp live kinds node offsets p ret hdr:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node)) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(p,s)=(ret,t) ->globals t=globals s ->
writes_within(node_changed node offsets)(memory s)(memory t) ->(index_table_frame track) t hdr.
Proof.
intros (out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & _) In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros (i & Member & Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.


Theorem framed_branch_attachment_table (track:bool) {F}(s t:state 64 F) h hp live kinds br i child a rhs hdr:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
eval s a=Some(ValWord(QpJ.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
(index_table_frame track) t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(store_keeps_bindings _ _ _ _ E)as(_ & G).
apply((framed_pool_node_table_frame track) s t h hp live kinds br [32+i*8] (panLang.Store a rhs) None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off [<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(stored_word s t a rhs _ _ A R E)as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QcKx.

Module QchF.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QcN QcKx.
Theorem framed_split_terminal_table (track:bool) {F}(s t:state 64 F) h hp live kinds br v vl ptr size hdr:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->has_word s v ptr ->has_word s vl size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(seq_done _ _ _ _ Run) as(u & A & B).
destruct(terminal_value_frame s u t(w2n hp) kinds live br (strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia) Blocks In Kind Graph Br V L A B) as(Post & G & Loc & Away).
assert(W:QaG.writes_within(QaSx.node_changed br [160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((framed_pool_node_table_frame track) s t h hp live kinds br [160;168] (terminal_stores(strlit "br")v vl) None hdr Pool In);try assumption.
intros off [<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition split_terminal_table {F} := @framed_split_terminal_table true F.
End QchF.

Module Qc8O.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QcKx QchF QcN.
Theorem framed_split_attached_table (track:bool) {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_attach lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->split_buffer s h hp live kinds key len ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")(key+n2w 1)%w /\has_word en(strlit "nlen")(len-n2w 1)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
pose proof Pool as(out0 & dst0 & sec0 & Hp0 & _ & _ & Room0 & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_leaf) M B eq_refl Enter) as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])en) by(intros q [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh en z hp ret (path_code _ _ (proj1 M) _ _ Enter) Hp0 Cap Sc Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(index_table_frame track) z hdr).
{ apply((transport_index_table_frame track) en z hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(split_allocated_leaf start en z h hp live kinds _ _ ptr size ret M B Enter Pool (split_buffer_tail s h hp live kinds key len Nz Buf) Ni Ln Pt Sz Alloc) as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Keys:has_word after lf hp /\has_word after(strlit "br")br /\has_word after k key).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf) as ((Alt & _) & _);destruct Alt as [Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0) in Bytes.
destruct(small_nibble_index after key Bytes) as(i & I & Byte).
pose proof(split_slot_address after _ _ br key i N Key Byte) as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->extended_kind kinds hp leaf_block n=kinds n).
{ intros n H;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((framed_branch_attachment_table track) after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br i hp _ (Var Local lf) hdr New (or_introl In) (eq_trans (Old br In) Kind) I Low Tz Addr Leaf Write).
Qed.
End Qc8O.

Module Qc8P.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import Qc8O QchF QaeC QcN.
Lemma framed_split_named_table (track:bool) {F}(start s t:state 64 F) h hp live kinds br lf k l v vl hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->split_local_input s h hp live kinds k l v vl ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_step lf k l v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B Site P In Kind Br FB FK (key & len & ptr & size & K & L & V & VL & Buf) Low Table Run.
pose proof(branch_guard s l len (n2w 0) L)as G;unfold split_step in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(take_true _ _ _ _ G)in Run;exact((framed_split_terminal_table track) s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(take_false _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((framed_split_attached_table track) start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.


Theorem framed_two_leaf_pool_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
split_path_pool s h hp live kinds ->
split_local_input s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
split_local_input s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
(index_table_frame track) t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
pose proof Pool as(out & dst & sec & H0 & _ & _ & Room & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(branch_fresh en z hp val(path_code _ _ (proj1 M) _ _ Enter) H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(index_table_frame track) z hdr).
{ apply((transport_index_table_frame track) en z hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(split_allocated_branch start en z h hp live kinds val M B Enter Pool Alloc) as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
destruct(returning_sequence one _ entry u ret eq_refl Tail) as(x & A & T1).
destruct(returning_sequence two _ x u ret eq_refl T1) as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _)) as At2.
set(h0:=heap_next hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
assert(R:live0 hp) by(right;reflexivity).
assert(T:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(F1:split_local_input entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply transport_split_input;[exact First| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:split_local_input entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact Second| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((framed_split_named_table track) start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 Low Tz A)as Tx.
destruct(split_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 A) as(h1 & live1 & ks1 & P1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:split_local_input x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact F2| |exact Keep1];intros name w _ W;unfold has_word;rewrite L1;exact W. }
pose proof((framed_split_named_table track) start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 Low Tx B2)as Ty.
destruct(split_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 B2) as(h2 & live2 & ks2 & P2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
exact Ty.
Qed.
End Qc8P.

Module Qb0C.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import Q82 QaQu QaEf QaMh Qes.
Import QcN.
Theorem framed_split_extension_table (track:bool) {F}(start s t:state 64 F) h hp live kinds nib len child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct Fresh as(_ & _ & _ & Gl & Away).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition split_extension_table {F} := @framed_split_extension_table true F.
Theorem framed_tail_split_extension_table (track:bool) {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret hdr:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(index_table_frame track) u hdr ->(index_table_frame track) t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E.
destruct(clock s=?0) eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _) in E;[discriminate|];injection E as <-;exact H. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
apply End;exact((framed_split_extension_table track) start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.


Theorem framed_leaf_split_end_table (track:bool) {F}(start s t:state 64 F) h hp live kinds nib pl child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live_child live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
eapply((framed_tail_split_extension_table track) start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qb0C.

Module QasS.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC QaeR Q4a Q82 Qci.
Import Qaco Qc8P Qb0C QcN.
Theorem framed_leaf_split_binding_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:split_local_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:split_local_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((framed_two_leaf_pool_table track) start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & _ & _ & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
exact((framed_leaf_split_end_table track) start after u h next more ks ek pl hp ret hdr M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) (or_intror Live) X Y Z Low Tz End).
Qed.
End QasS.

Module Qatb.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q5I Qh9.
Import Qadn QasS QcN.
Import QuI Qzv Q3Q QaI Qag.
Definition push_cursor {F}(u:state 64 F)(parent key level len:word 64):=
has_word u top_key parent /\has_word u(strlit "key")key /\has_word u(strlit "level")level /\has_word u(strlit "klen")len.
Theorem extension_delete_prefix_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start delete_prefix_binding s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(delete_prefix_binding,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->has_word s k w ->has_word t k w) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
push_cursor u parent key level len /\evaluate(allocating_push true,u)=(None,z) /\t=leave_local s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Enter & Run & _ & Site & Arm & ->).
pose proof(path_code _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(normal_bind_clock _ _ _ _ _ _ _ E)as Tick.
assert(Call:QJ.entry_call s(strlit "common_prefix_length")insertion_prefix_args pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(insertion_matched_prefix s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl & -> & Bsl & Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(split_read_frame s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE)as(P & _).
assert(T:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u delete_match_guard=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,delete_match_guard;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then (n2w 1:word 64) else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold extension_choice in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(take_true _ _ _ _ Guard)in Arm.
assert(Nu:has_word u(strlit "node")node)by exact N.
rewrite(assign_from_word _ _ _ _ _ Nu Arm);left.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply leave_word;[congruence|];unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(take_false _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End Qatb.

Module Qb0D.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Import Qatb QDO QuI.
Definition ext_delete_arm:=match kind_dispatch with If _ _ (If _ arm _) =>arm|_=>panLang.Skip end.
Theorem extension_delete_arm_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start ext_delete_arm s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k w,List.In k [strlit "go";strlit "top"] ->has_word s k w ->has_word t k w)) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u parent key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & At1 & R1 & ->).
pose proof(node_field_value s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:has_word a(strlit "node")node)by exact Nd.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 R1)as(v & mid & Read2 & Site & Run & ->).
pose proof(node_field_value a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
change(reached origin start delete_prefix_binding en)in Site.
assert(S:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "node")node /\has_word en(strlit "key")key /\has_word en(strlit "level")level /\has_word en(strlit "klen")len).
{ unfold en,a,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S & L & N & X & Y & Z).
destruct(extension_delete_prefix_cases start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R & _ & _ & P & T & Keep)|(Fit & u & last & A & P & T & N' & Cursor & Call & _)].
- left;split;[repeat(apply leave_word;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w [<-|[<-|[]]] W;repeat(apply leave_word;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End Qb0D.

Module QaMn.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QcN QFt Qb0D Qme QsH.
Definition node_hash_uncached:=match function_body guestFn_node_hash with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem hash_table_via_uncached_from {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
(forall u,reached root start node_hash_uncached u ->memory u(node+n2w 24)%w=Word(n2w 0) ->
has_word u(strlit "node")node ->split_path_pool u h hp live kinds ->sponge_block_table u hdr ->
forall fin,evaluate(node_hash_uncached,u)=(Some(panSem.Return ret),fin) ->sponge_block_table fin hdr) ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(sponge_block_table last hdr);apply(Cold en Next Cell);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;exact T.
Qed.
End QaMn.

Module QaQC.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QadT QaL ProtectedGlobal QaW Qa1 QaB1 QaC.
Definition publish_root_digest:=match node_hash_uncached with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem publish_root_digest_table {F}(s t:state 64 F)hdr node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
sponge_block_table s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=Word dst /\sponge_block_table t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact Node).
assert(Du:has_word u(strlit "h")dst)by(unfold has_word;rewrite Lu;exact Dst).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store)as(_ & W & Away).
destruct(store_keeps_bindings _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(sponge_block_table_frame s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(full_globals_sound (strlit "bs") _ (@preserves_key_sound F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.
End QaQC.

Module QaPA.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QAw QaLP QaMn QFt QsH QuI Qs4.
Definition uncached_root_table_from {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start node_hash_uncached s ->split_path_pool s h hp live kinds ->live node ->has_word s(strlit "node")node ->
memory s(node+n2w 24)%w=Word(n2w 0) ->sponge_block_table s hdr ->evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Theorem nonempty_root_digest_table_from {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->uncached_root_table_from root start h hdr ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:sponge_block_table z hdr).
{ apply(hash_table_via_uncached_from root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(QdD.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(sponge_block_table_frame after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qha.globals_check_sound _ copy_globals_env call eq_refl after u None C Copy);reflexivity end.
Qed.
End QaPA.

Module QaUo.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qad Qat QaQC Qfx QaK6 QaI.
Definition allocate_root_digest:=match node_hash_uncached with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem allocate_root_digest_table {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair Low Base T E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(heap_ptr_at s p)in Gp;unfold heap_ptr_at in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:sponge_block_table en hdr).
{ apply(sponge_block_table_frame s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(publish_root_digest_table en fin hdr node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt heap_limit);lia) Tab Tail)as(_ & _ & Fini);exact Fini.
Qed.
End QaUo.

Module QaTv.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qad Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo QAw.
Import Qao Qkd Qci QaiA QUk Qcz Qau Qj6.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem returning_node_rlp_view_from {F} (root:prog 64)(start s t:state 64 F)node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\
((memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s) \/
exists en z rv,reached root start(function_body guestFn__node_rlp_fill)en /\has_word en(strlit "node")node /\
en=set_locals (locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\
evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\
memory t=memory z /\globals t=globals z /\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(guarded_returns entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:has_word entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as <-.
2:{ destruct(return_pair_words entry last (Var Local(strlit "cached"))(leaf_field 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as <-;eauto) (scalar_load_word entry _) More)as(a & b & -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test (Seq ?call ?end_),_)]=>
change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;
destruct(returning_sequence test _ entry last ret eq_refl More)as(u & Test & More2);
assert(Same:u=entry)by(exact(mpt_fail_guard _ _ entry u C Test));subst u;
destruct(returning_sequence call end_ entry last ret eq_refl More2)as(mid & Fill & End)
end.
destruct(ordinary_call_exit _ _ _ _ _ Fill Logic.I)as(args & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(N:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _ (Seq ?test _) _=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(function_body guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct(return_pair_words _ last (leaf_field 8)(leaf_field 16)ret (scalar_load_word _ _)(scalar_load_word _ _) End)as(a & b & -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End QaTv.

Module QaUp.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qad Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo QAw.
Definition returned_root_encoding_from {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start(function_body guestFn_node_rlp)s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\heap_ptr_at t next /\
w2n hdr<=w2n next /\w2n next<=w2n heap_limit /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table t hdr.
Theorem uncached_table_from_encoding_from {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->returned_root_encoding_from root start h hdr ->uncached_root_table_from root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(allocate_root_digest_table after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End QaUp.

Module QaVj.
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
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import Qae9 Qau QaA QJI.
Import Qfq QPX Qacn QcR.
Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
End QaVj.

Module QaXD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkT QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkm Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau QeC.
Import Ast.
Import Qda Qgb Qj5.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkn QaI QeR QdQ.
Import asm.
Import QkU Qaj QaC Qaq Qa8.
Import Ql4 Qmv.
Import Qgt QaZ Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlY QlS Qld.
Import Parameters.
Import Qk5 Qmi Qmh QmW Qmk.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmm QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlV QaL QjY Qmq Qax.
Import Qnx QlE Qnl QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qiu Qkt QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe8 QgZ Qoi Qbh.
Import QN QJ QbG Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qne QaP Ql6 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgh QuT Qn0.
Import alignment.
Import QmK Qap Qie QcH.
Import QBt Qao QaN QbU Qjr Qcl.
Import QgV QhL.
Definition encoding_site(p:prog 64):=match p with Dec k One (panLang.Load One _) _=>bool_decide(k=strlit "cached")|_=>false end.
Lemma encoding_excluded:forallb(excluded_entry encoding_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma encoding_outside_writers:forallb(excluded_entry encoding_site QhL.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_encoding {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site encoding_site early_calls a=true ->encoding_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ encoding_excluded _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem encoding_runtime_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
encoding_site p=true ->reached QG.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u) /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_encoding first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_encoding sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_encoding sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)].
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ encoding_site encoding_outside_writers Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QaXD.

Module QaWf.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qad Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo QAw.
Import Qao Qkd Qci QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Definition root_encoding_layout {F}(s:state 64 F)hdr:=exists hp,heap_ptr_at s hp /\w2n hdr<=w2n hp /\w2n hp<=w2n heap_limit /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table s hdr.
Lemma encoding_layout_frame {F}(s t:state 64 F)hdr:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->root_encoding_layout s hdr ->root_encoding_layout t hdr.
Proof.
intros Mem Gl Dom (hp & Hp & Low & Fit & Scr & Tab);exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold keccak_scratch_layout in *;rewrite Gl;exact Scr.
- apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem root_encoding_via_fill_from {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->
(forall s hp live kinds,reached root start(function_body guestFn_node_rlp)s ->split_path_pool s h hp live kinds ->
w2n hp<=w2n heap_limit /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier) ->
(forall en z hp live kinds node rv,reached root start(function_body guestFn__node_rlp_fill)en ->
split_path_pool en h hp live kinds ->live node ->has_word en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
root_encoding_layout en hdr ->evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->root_encoding_layout z hdr) ->
returned_root_encoding_from root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
assert(Initial:root_encoding_layout s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap & Scratch);destruct Pool as(o & d & sec & Hp & _ & _ & Floor & _).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:root_encoding_layout t hdr).
{ destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- exact(encoding_layout_frame s t hdr Mem Gl Dom Initial).
- apply(encoding_layout_frame z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next & Facts);exists ptr,len,next;auto.
Qed.
End QaWf.

Module QaWg.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaPA QHf QFt QsH.
Theorem index_root_table_from {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->uncached_root_table_from origin start h hdr ->reached origin start(function_body guestFn_mpt_root)s ->
indexed_path_graph s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At (hp & out & scratch & root & sec & live & kinds & Hp & Hs & K & Room & Lo & Kl & High & (Cell & Secure) & Blocks & Graph & Valid & Paths & Height) H O Low Fit T E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_frame s t h dst ret C H Cell O Fit E)as(G & Before).
apply(sponge_block_table_frame s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:split_path_pool s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(nonempty_root_digest_table_from origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End QaWg.

Module Qbe8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat Qao Qfx QbxX QEB Qkp Qae Qae9 Qma QcN Qad QbV QQ QJ Qbn QZ Qa1 QcX Qes QaN Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import QaVj QaLP Qacn QPX QaT Qj6 Qau QaA QaI QaG Qha.
Local Opaque evaluate guest_table.
Theorem empty_index_builder_frame {F}(s t:state 64 F) mark dst ret:
mapped s ->heap_ptr_at s mark ->w2n mark<=w2n heap_limit ->has_word s(strlit "n")(n2w 0) ->
has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t mark /\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(av & pc & ls & rt & v & z & last & _ & Look & Get & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s))z (Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & b & ps & sh & h & fin & end_ & [= <-] & L & New & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h (proj1 M) Hp Cap R S New)as((-> & Room & Limit & G & Keep) & Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:has_word head(strlit "i")(n2w 0))by reflexivity.
assert(N:has_word head(strlit "n")(n2w 0))by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(index_loop,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ head final ret eq_refl Phase)as(after & Root & Rest).
assert(Mh:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:has_word head(strlit "out")dst)by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(C:code head=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in * end.
destruct(empty_index_root_frame root_entry mid mark dst value C eq_refl (proj1 Handle) eq_refl Fit Call)as(Gl & Before).
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ final ret eq_refl Rest)as(released & Release & End).
assert(Mark:has_word (set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect (set_locals(locals head)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released final (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End Qbe8.

Module Qa1w.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaPA QHf QFt QsH.
Import QaWg Qbe8 Qcz Qj6 Qau QaVj Qao Qacn QPX.
Theorem index_root_tail_table_from {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->uncached_root_table_from origin start h hdr ->reached origin start index_root_tail s ->
indexed_path_graph s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(index_root_table_from origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(sponge_block_table_frame (set_locals(locals s)mid) released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End Qa1w.

Module Qa0j.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import QdD QayT QvX Qaxo QcP Qes Qayp QJI QdS QbV QaA QaT Qha.
Local Opaque guestAst guest_table evaluate.
Import QaLP QaMn QFt QsH QuI Qs4.
Import QbP Qad Qat QaQC Qfx QaK6 QaI.
Import QaPA QaUo QAw.
Import Qao Qkd Qci QaiA QUk Qcz Qau Qj6.
Import QaTv QaUp.
Import QaVj Qacn QPX QaXD QaWf QaWg Qa1w QHf.
Import QfE Qaa.
Definition indexed_encoding_fill_at {F}(start:state 64 F)h hdr (en:state 64 F):=forall z hp live kinds node rv,
reached QG.entry_call start(function_body guestFn__node_rlp_fill)en ->
split_path_pool en h hp live kinds ->live node ->has_word en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
root_encoding_layout en hdr ->evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->root_encoding_layout z hdr.


Theorem timed_root_tail_via_fills {F}(start s t:state 64 F)h hdr dst mark ret lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
(forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en) ->
reached QG.entry_call start index_root_tail s ->indexed_path_graph s h ->
has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(index_root_tail_table_from index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(uncached_table_from_encoding_from index_root_tail s h hdr Ms Low).
apply(root_encoding_via_fill_from index_root_tail s h hdr Ms Low).
- intros u hp live kinds P (o & d & sec & Ptr & Rest).
destruct(encoding_runtime_layout start u (function_body guestFn_node_rlp) M Base eq_refl (reached_trans _ _ _ _ _ _ At P))as((next & Hp & _ & Cap) & Scr).
rewrite Ptr in Hp;injection Hp as <-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(reached_exit_clock _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia) z hp live kinds node rv (reached_trans _ _ _ _ _ _ At Site) Pool Member N Miss Layout Run).
Qed.
End Qa0j.

Module Qc8Q.
Import alignment.
Import QZ.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QMX.

Import QaTu.
Import QaYX QaXB Qud Qaj.
Import asm.
Import Qa2K QsH QJ3 Qdj QvE QQ4.
Import Qa6G QpJ Qcy.
Import Qa6H Qa0 Qbq QUk.
Import Qbuz.
Import Qbdc.
Import Qh9 Qbrg.
Import QbxS QAw.
Import QQr QaG QaQu.
Import Q5u QbxT.
Import Qs4 Q5K.
Import Q2V Q7c QIk Qchy Q2H Q6K.
Import QMX QEN QkM.
Import Qanf QwZ Qchk QHf QaiE QaN Qes.
Theorem index_encoder_preserves_paths {F}(s t:state 64 F) h dst w ret:
code s=guest_table ->indexed_path_graph s h ->allocated_through(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros C (hp & out & d & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Blocks & Graph & Valid & Paths & AboveKeys)
(hp2 & P2 & _ & Hi) Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp) as Limit;destruct(rlp_word_output_range s t dst w ret C D W ltac:(lia) E) as(k & B & _ & G & Outside).
destruct(frame_high_paths s t(w2n h+16)(w2n hp)kinds live word_encoder (Some(panSem.Return ret)) ltac:(lia) Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia)) as(New & AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(trie_handle h root sec));[|exact Handle];intros a [->| ->];apply Outside;right;[lia|rewrite frame_slot_offset by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In) as Fit;pose proof(NodeLow n In) as Above.
destruct(structural_word_in_block (kinds n)n a ltac:(lia) Edge) as(Lo & _);apply Outside;right;lia.
Qed.
End Qc8Q.

Module QbFE.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QMX Qchx Q7t QaWe QbQ.
Import QHf Qc8Q.
Lemma paths_at_set_call {F}(start row st:state 64 F) h i:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->indexed_path_graph row h ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
has_word st(strlit "m")h /\indexed_path_graph st h.
Proof.
intros M B Seen H Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(installed_index_workspace start row trie_row M B eq_refl Seen) as(dst & _ & Key & Floor).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(index_encoder_preserves_paths entry z h dst i val C Own Floor Key D W Run)].
Qed.
End QbFE.

Module Qbe9.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
sponge_block_table s hp ->w2n hp<=w2n next -> FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as <-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst guest_table evaluate.
Theorem block_table_at_row_setter input ctxt s0 k row st hdr i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start trie_row row ->has_word row(strlit "i")i ->sponge_block_table row hdr ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->sponge_block_table st hdr.
Proof.
intros D start Seen Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(indexed_row_key_below_block input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia) Run)as(n & Limit & _ & G & Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own (N.le_refl _) Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End Qbe9.

Module QbUy.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QMX Qa73 Qs4 Qanf.
Import Qa6E.
Import QHf Qbrh Q2H.
Import alignment.
Import QOK QIk QQr QxZ.
Import Qae9 QPX QaAf Q0u Qacn QapV QanM.
Lemma setter_entry_handle {F}(s:state 64 F) h k a b c d ls rt:
code s=guest_table ->has_word s k h ->
QJ.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d] setter_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H (vs & Args & Look & _);cbn [OPT_MMAP] in Args;change(eval s(Var Local k)) with (FLOOKUP(locals s)k) in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,declmpt_set in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbUy.

Module QbUz.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QXl.
Import QbuA Qaja.
Import QcN.
Lemma indexed_delete_zero_table {F}(s t:state 64 F) hdr:
mapped s ->has_word s(strlit "root")(n2w 0) ->sponge_block_table s hdr ->
evaluate(setter_delete,s)=(None,t) ->sponge_block_table t hdr /\has_word t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_wrapper entry z v (proj1 M) N Run) as(-> & Mem & G).
split;[|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(sponge_block_table_frame s _ hdr hdr Table (N.le_refl _)).
- exact(G (strlit "bs") ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma indexed_root_store_table {F}(s t:state 64 F) hdr handle newroot ret:
has_word s(strlit "m")handle ->has_word s(strlit "root")newroot ->w2n hdr<=w2n handle ->sponge_block_table s hdr ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros H R Low Table E;destruct(setter_store_trace s t handle newroot ret H R E)as(G & _ & Mem).
apply(sponge_block_table_frame s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End QbUz.

Module QctJ.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QcN QaN.
Theorem assign_leaf_block_table {F}(s t:state 64 F) hdr dst args:
code s=guest_table ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->
exists r,has_word t dst r /\sponge_block_table t hdr.
Proof.
intros C (hp & Ptr & Floor & Cap) Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(leaf_fresh entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H) Leaf)as(-> & _ & _ & G & Mem).
exists hp;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(sponge_block_table_frame s _ hdr hdr Table (N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End QctJ.

Module QctK.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QMX.
Import Qa75 Q2c QHf QS9.
Import QcN QaN QctJ.
Definition table_null_row_result {F}(t:state 64 F) h:=exists r,has_word t(strlit "result")r /\sponge_block_table t h /\inactive(strlit "go")t.
Lemma table_null_relink {F}(s t:state 64 F) h r:code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")r ->
sponge_block_table s h ->inactive(strlit "go")s ->evaluate(insert_tail,s)=(None,t) ->table_null_row_result t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E) as(u & Write & Rotate).
unfold write_parent_link in Write;pose proof(branch_guard s _ (n2w 0)(n2w 0) Slot) as G.
rewrite(take_true _ _ _ _ G) in Write;rewrite(assign_from_word _ _ _ _ _ R Write) in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate) as Obs.
exists r;split;[unfold has_word;rewrite(framed_sound (strlit "result") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(sponge_block_table_frame en t h h Ready (N.le_refl _));[rewrite (f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,has_word;rewrite(framed_sound (strlit "go") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition table_null_row_step {F}(start:state 64 F) h p:=forall s t,reached QG.entry_call start p s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->allocated_through(w2n h)(globals s) ->sponge_block_table s h ->
evaluate(p,s)=(None,t) ->table_null_row_result t h.
Lemma table_null_row_decl {F}(start:state 64 F) h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->
table_null_row_step start h p ->table_null_row_step start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) Credit Own Run) as(r & Res & Ready & Off).
exists r;split;[now apply leave_word|split;[exact Ready|apply leave_word;assumption]].
Qed.
Theorem table_null_indexed_row {F}(start:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->table_null_row_step start h insert_row.
Proof.
intros M B;unfold insert_row,outer_step;cbn [first_loop function_body guestFn__mpt_insert_node body].
do 4 (apply table_null_row_decl;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);
destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _ (n2w 0)(n2w 0) Nd) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test)) as Leaf.
destruct(assign_leaf_block_table en last h (strlit "r") _ (path_code _ _ (proj1 M) _ _ Leaf) Credit Own Choice) as(r & R & Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
apply(table_null_relink last t h r);[rewrite Code;exact(path_code _ _ (proj1 M) _ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "slot") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "go") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QctK.

Module Qc8R.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QaOE QcR Qux QaT Qes.
Import QMX.
Import Qa75 Qa32 QS9.
Import QctK QcN QaN.
Lemma one_table_insertion_row {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
allocated_through(w2n h)(globals s) ->sponge_block_table s h ->evaluate(While descent_guard insert_row,s)=(None,t) ->table_null_row_result t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(table_null_indexed_row start h M B (dec_clock s) u Site Nd Slot Credit Own Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem empty_root_insert_table {F}(start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")(n2w 0) ->allocated_through(w2n h)(globals s) ->sponge_block_table s h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(one_table_insertion_row start entry u h M B Site N ltac:(reflexivity) ltac:(reflexivity) Credit Own Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qc8R.

Module Qc8S.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QXl.
Import Qaja QMX.
Import Qbdd QS9 Q2c Q0u Qa75 QbUv.
Import Qc8R QcN QaN.
Lemma root_insert_call_table {F}(start s t:state 64 F) hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "root")(n2w 0) ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "root")r /\sponge_block_table t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_root_insert_table start entry z hdr v M B Visit N Credit Table Run)as(r & -> & Kept).
exists r;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End Qc8S.

Module QbUA.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QMX Qa73 Qs4 Qanf.
Import Qa6E.
Import QHf Qbrh Q2H.
Import alignment.
Import QOK QIk QQr QxZ.
Import QaiE Q0u.
Import QcN QaN Qdd Qah Qbb.
Local Opaque guestAst guest_table evaluate.
Theorem indexed_key_allocation_floor {F}(start st before:state 64 F) handle (hdr:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")handle ->
allocated_through(w2n hdr)(globals st) ->child_run setter_body st setter_root_site before ->
allocated_through(w2n hdr)(globals before).
Proof.
intros M B Site Hm (hp & Hp & Floor & Bound) Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:has_word entry(strlit "m")handle) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec)as(hashed & Room & Ret & _).
destruct Ret as(_ & Next & Cap & _).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(heap_next hp(n2w(2*key_words hashed n))));lia.
Qed.
End QbUA.

Module QbxY.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QcJ.
Import QCt.
Import QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QXl.
Import Qaja.

Import QMX.
Import QS9 Q0u Qbdd QbOD.
Import QbUz Qc8S QcN QaN QbUA QxL QaiE QyD Qa73 QEN Qab QaT QaL QaA QvX.
Lemma empty_root_arm_table {F}(start s t:state 64 F) hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_update_arm s ->
has_word s(strlit "root")(n2w 0) ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "root")r /\sponge_block_table t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
destruct(negb _) eqn:Side.
- destruct(indexed_delete_zero_table s t hdr (path_mapped _ _ _ _ M At) Root Table E)as(Keep & Key);exists(n2w 0);auto.
- exact(root_insert_call_table start s t hdr M B At Root Credit Table E).
Qed.
End QbxY.

Module Qc8T.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import QaM3.
Theorem mpt_initializer_hash_before_index {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(returned_allocation_prefix mpt_first_allocations _ s t hp ret eq_refl C H Hi E) as Prefix.
destruct(allocation_result mpt_first_allocations hp(globals s)) as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence mpt_hash_allocation _ u t ret eq_refl Tail) as(b & Alloc & Next).
destruct(allocate_global_layout u b _ 40 out Cu Ptr Upper eq_refl Alloc) as(Room & High & Al & Gb).
set(after_hash:=heap_next out(n2w 40)) in *.
assert(Hb:heap_ptr_at b after_hash) by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu) as Cb.
destruct(returning_sequence mpt_key_allocation _ b t ret eq_refl Next) as(z & Key & End).
destruct(allocate_global_layout b z _ 16 after_hash Cb Hb High eq_refl Key) as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cb) as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End Qc8T.

Module Qb79.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB4 QaW Qa1.
Import list.
Import QaM3 QJ Qah Qie Qay Qjr Qce Qcx Qne QcB QaN QbR QcX Qan Qao ProtectedGlobal QbG QaL Qau.
Import extra.
Import Parameters.
Import QhY Qiu Qkt QbV Qax Qp1 Qbc QG Qa1 Qlm.
Import QcJ QxL Qap QbU.
Import QgV QtF Qjl Qne.
Import QbBx.
Import QafN Qc8T Qao QPX.
Theorem after_startup_index_hash_order {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->index_workspace_site p=true ->reached QG.entry_call start p u ->
exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_index_workspace first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_index_workspace sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_index_workspace sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_index_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_index_workspace mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & rt & v & fin & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn L)as ->.
destruct(mpt_initializer_hash_before_index (set_locals ls(dec_clock d)) fin hp v (proj1 Md) Ptr Hi Run)as(out & key & Hash & Key & Low).
destruct mpt_scratch_checks as(Ch & Sh & _);destruct mpt_index_checks as(Ck & Sk & _).
exists out,key;split;[rewrite(proj2(reached_keeps_key _ _ Ch _ _ _ _ (proj1 Me) Sh T5));exact Hash|split;[rewrite(proj2(reached_keeps_key _ _ Ck _ _ _ _ (proj1 Me) Sk T5));exact Key|exact Low]].
Qed.
End Qb79.

Module QbuB.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QcN Qavt Qx4 Qap Qb9 QaD Qaj QQ Qbn Qa1 Qav Qes QY QaJ Qak Qab Qbw.
Import SourceSemantics.
Import Qavt Qb79.
Definition hash_before_block {F}(s:state 64 F):=exists out bs,
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst guest_table evaluate.
Theorem indexed_setter_hash_order input ctxt s0 k row st i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start trie_row row ->has_word row(strlit "i")i ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->hash_before_block st.
Proof.
intros D start Seen Ix (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(after_startup_index_hash_order (set_clock k s0) row trie_row M (declaration_base _ _ _ D) eq_refl Seen)as(out & scratch & Hash & K0 & Range).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(indexed_row_key_below_block input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia) Run)as(n & Limit & _ & G & Mem).
rewrite Key in K0;injection K0 as <-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End QbuB.

Module Qb0E.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QMX Qa73 Qs4 Qanf.
Import Qa6E.
Import QHf Qbrh Q2H.
Import alignment.
Import QOK QIk QQr QxZ.
Import QaiE Q0u.
Import QcN QaN Qdd Qah Qbb.
Local Opaque guestAst guest_table evaluate.
Import Qbe9 QbuB QAX Qap QBa QeE QdD.
Theorem indexed_any_key_table {F}(start st before:state 64 F) handle hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")handle ->hash_before_block st ->
allocated_through(w2n hdr)(globals st) ->sponge_block_table st hdr ->child_run setter_body st setter_root_site before ->
sponge_block_table before hdr.
Proof.
intros M B Site Hm (out & bs & Hash & Bs & OutSpan) (hp & Hp & Floor & Bound) Table Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:has_word entry(strlit "m")handle) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site)as(Layout & _).
assert(Base:w2n sponge_frontier<=w2n bs).
{ destruct Table as(b & tab & G & _ & Below & _);rewrite Bs in G;injection G as <-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table (N.le_refl _) Bs).
- assert(Q:keeps_key(strlit "bs")after_init_name (function_body guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (_,entry) C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=word_points_to a(memory st a)).
refine(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+ pose proof(w2n_lt bs);lia.
+ intros x ->;lia.
+ destruct Layout as(_ & _ & _ & _ & StateEnd & PadEnd);unfold hash_permissions;repeat split;intros x -> (Overlap & _);lia.
Qed.
End Qb0E.

Module Qa76.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QafN QapV QanM.
Import QaWe.

Import QEN.
Import Q7t Q1Q QaT QaA QaL QJZ QaAf Qau Qao.
Import Qa73.
Import QMX Qa6E QXl Qanf Qs4.
Import QHf Q0u QOK QIk.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.


Import Qb0E QbuB QbxY QbUA QbUz QcN QaN.
End Qa76.

Module QbuC.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Definition indexed_set_call:=match trie_row with DecCall _ _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f [Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark trie_row indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qacn QbUy Qfq Qbe9 QcN Qab Qak QG QaN Qav QxL QanM.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import QbxY Qcz Qau QaAf Qao.
Import Qa76 QbuB QbFE QHf QS9 Q7t QaZ QbQ.
Local Opaque guestAst guest_table evaluate.
End QbuC.

Module QaOM.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QEN QafN QapV QanM.
Import QaWe QbQ.
Import Qbe9 Q7t QcN.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import QcR.
Import QbuC Qa76 QS9 QHf.
Definition table_and_tree {F}(s:state 64 F) hdr h:=indexed_path_graph s h /\sponge_block_table s hdr /\has_word s(strlit "m")h.
End QaOM.

Module QctL.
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
Import QdW QfR Qfo QfO QfD Qap Qfh.
Import Qae9 Qau QaA QJI.
Import Qfq QPX Qacn QcR.
Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Import QaOL QbFE QaOM Qa76 QHf QaiE.
End QctL.

Module Qbot.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QDB Qnj Qnm Qnv Qa0 QvE.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QMX.
Import Q4a QC8 Qme Qvp.
Import QbFy Qhi QaM.
Import QFt Qa32 QaXC QS9.
Lemma stored_delete_arm {F}(s t:state 64 F) h node:
code s=guest_table ->has_word s(strlit "node")node ->path_returned_root s h node ->evaluate(delete_leaf_arm,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl s t None C E) as Obs.
pose proof(returned_path_frame s t h node delete_leaf_arm None Own E (f_equal fst Obs)(f_equal snd Obs)) as Ready.
destruct(leaf_delete_value s t node C N E) as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply pool_returned_root in Ready as(hp & live & ks & Pool & _);apply pool_returned_root;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import QcN Qa1 QZ Qs4.
Lemma framed_invalidate_reachable_block_table (track:bool) {F}(s t:state 64 F) hdr h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->has_word s(strlit "node")node ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(invalidate_site,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _) Nz N Low Table E;[contradiction|].
destruct(invalidate_call_words s t node C N E)as(G & W).
destruct(invalidate_footprint s t node C N E)as(Loc & Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=trie_block_bytes(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Definition invalidate_reachable_block_table {F} := @framed_invalidate_reachable_block_table true F.
Theorem framed_leaf_delete_row {F}(s t:state 64 F) h node hdr:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Choice).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Ne:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node (n2w 0) Ne) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in Choice.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) Choice) as(val & z & Read & _ & Run & ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1)) by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite <-Tag;destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 (n2w 1) val Ne Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
destruct(seq_done _ _ _ _ Rest) as(u & W & Arm).
assert(Nn:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(invalidate_path_result en u h node C Own Nz Nn W) as(Post & Mem & Loc).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Nn).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Arm.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm) as(r & R & Ready).
pose proof(invalidate_reachable_block_table en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl u z None Cu Arm)as Obs.
assert(Tz:sponge_block_table z hdr).
{ apply(sponge_block_table_frame u z hdr hdr Tu (N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Tz|split]].
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "go") delete_leaf_arm eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "top") delete_leaf_arm eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End Qbot.

Module QcKy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import Qms QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import QmP QAW QA8 QBw Qnr Qax QeR QAk Qnv QbV Qp1.
Import QBE QyU QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QbgZ QaI Qag QbB Qi5 QgB Qci.
Import QCo QblX QbQ Qg7 QyV Qzk Qbi7 Qdk.
Import QCz QaT Qes.


Import QaW.
Import QIt.
Import QaiD Qab2 Qaez Qje QjG Qcc.
Import QXl.
Import QbuA Qaja.
Import QMX.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import QbxU QbxV Qat QaA.
Import QbFA QS9 QFt Q0u Qbdd Qadn QHf Q2c Qh9 QQ4 QvE QIk.
Import Qbot QcN.
Lemma framed_leaf_descent_end {F}(s mid:state 64 F) h node hdr:
code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
exists r,has_word mid(strlit "res")r /\sponge_block_table mid hdr /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1))) by reflexivity;rewrite Go in Run;cbn [bool_decide] in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[v|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct v;try contradiction;discriminate Run.
- destruct(framed_leaf_delete_row (dec_clock entry) u h node hdr C Own Nz Tag Node Top Low Table Row) as(r & R & Ready & Off & Stack).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;exists r;split;[exact R|split;[exact Ready|cbn [stack_guard run_guard eval];rewrite Stack;reflexivity]].
Qed.
Theorem framed_leaf_delete_body {F}(s t:state 64 F) h node hdr ret:
code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(framed_leaf_descent_end s u h node hdr C Low Table Own Nz Tag Nd D) as(r & Res & Ready & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res E) as(-> & ->);exists r;auto.
Qed.

Theorem framed_leaf_delete_wrapper {F}(s t:state 64 F) h node hdr ret:code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(framed_leaf_delete_body entry finish h node hdr rv C Low Table Own Nz Tag N Inner) as(r & -> & Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|change(sponge_block_table u hdr)].
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem delete_leaf_table_update {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(encoded_index_buffer s h Forest) as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(framed_leaf_delete_wrapper entry z h node hdr v (path_code _ _ (proj1 M) _ _ Visit) Low Table Own Nz Tag N Run) as(r & -> & Ready).
exact Ready.
Qed.
End QcKy.

Module Qc8U.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qat Qma QtF QeU QaN QcJ.
Import QCt.
Import Qae9 QaiE QPX QwZ.
Import Qacn QafN QapV QanM.
Import QaWe.

Import QEN.
Import Q7t Q1Q QaT QaA QaL QJZ QaAf Qau Qao.
Import Qa73.
Import QMX Qa6E QXl Qanf Qs4.
Import QHf Q0u QOK QIk.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.


Import Qb0E QbuB QbxY QbUA QbUz QcN QaN.
Import QaOL.
Import Qms Qaja Qb72 Qs4 Q2c Qb0z Q0u QS9 QXl.
Import QcKy Qa76 Qctx.
End Qc8U.

Module Qc8V.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import QaSx QaC QpJ QbFz.
Import QcN Q93.
Import Qanf.
Theorem split_pool_scratch_frame {F}(s t:state 64 F) h hp live kinds hdr p res:
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(p,s)=(res,t) ->
(forall k,List.In k(List.map strlit ["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
writes_within(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len.
Proof.
intros(out & dst & sec & Ptr & Hash & Idx & Room & Low & KLow & Above & Secure & Blocks & Graph & Paths & High) Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,nibble_slice s key len(w2n hp) ->nibble_slice t key len(w2n hp)).
{ intros key len S;apply(frame_key_slice s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(nibble_cells_below key len (w2n hp)a (proj1 S) Lim Byte);lia. }
assert(Header:forall n,live n ->path_block(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[trie_block_bytes]in Fit;split;rewrite frame_slot_offset by lia;lia. }
split.
- exists out,dst,sec;rewrite (G(strlit "heap_ptr") ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch") ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch") ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite frame_slot_offset by lia;lia]|split;[exact Blocks|split]].
+ apply(heap_frame (trie_graph_assertion kinds live) _ _ _ W);[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);lia.
+ split;[|exact(stored_height_frame s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key & len & P & L & S & Away).
destruct(Header n In K)as(A & B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+ apply(sponge_block_table_frame s t hdr hdr Table (N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+ intros key len ((S & Away) & Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End Qc8V.

Module Qau2.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import QaSx QaC QpJ QbFz.
Import QcN Q93.
Import Qanf.
Import QaW Qc8V QAk.
Theorem framed_delete_push {F} ext(s t:state 64 F) h hp live kinds hdr fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(allocating_push ext,s)=(None,t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(delete_push_scratch_writes ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(split_pool_scratch_frame s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End Qau2.

Module Qavu.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Import Qatb QDO QuI.
Import Qai Qb0D Qatp Qaud Qau2.
Example ext_arm_push_route:unique_route [declaration_tail;declaration_tail;binding_tail;conditional_no] extension_push_mark ext_delete_arm(allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_ext_push_fields {F}(start u:state 64 F) node:code start=guest_table ->
reached QG.entry_call start(allocating_push true)u ->has_word u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(recover_route _ _ _ _ _ _ ext_arm_push_route C At)as(s & Site & Path).
destruct Path as(p & a & [= <-] & First & q & b & [= <-] & Second & r & mid & [= <-] & Bind & v & last & [= <-] & Cond & _ & <-).
assert(Cb:code b=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ C _ _ Site) First) Second)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc & ls & rt & val & z & _ & _ & ->).
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in destruct(shaped_one v(eq_sym Sh))as(w & ->);clear Sh end.
do 2 eexists;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem extension_push_arena_frame {F}(start u z:state 64 F) h hp live kinds hdr node:
mapped start ->guest_arenas u ->
reached QG.entry_call start(allocating_push true)u ->has_word u(strlit "node")node ->
split_path_pool u h hp live kinds ->sponge_block_table u hdr ->w2n hdr<=w2n h ->
evaluate(allocating_push true,u)=(None,z) ->
split_path_pool z h hp live kinds /\sponge_block_table z hdr /\
forall key len,split_buffer u h hp live kinds key len ->split_buffer z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & Bound & Floor & Order & _).
pose proof Pool as(out & dst & sec & Hp & _);rewrite Hp in Heap;injection Heap as <-.
destruct(reached_push_top start u true M At)as(parent & Top).
exact(framed_delete_push true u z h hp live kinds hdr fp sp parent (path_code _ _ (proj1 M) _ _ At) Sp Fp ltac:(lia) Order Top (reached_ext_push_fields start u node (proj1 M) At N) Pool Table Low Run).
Qed.
End Qavu.

Module QbBA.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QDB Qnj Qnm Qnv Qa0 QvE.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QIt Qer.
Import QaiD Qab2 Qaez QeR Qje Qi5 QgB QjG QbQ Qag Qcc.
Import QMX.
Import Q4a QC8 Qme Qvp.
Import QbFy Qhi QaM.
Import Qa32 QaXC QS9.
Import Qbot QaIt QFt QcN.
Theorem delete_dispatch_pool_table {F}(s t:state 64 F) h hp live kinds hdr node:
code s=guest_table ->has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in
has_word t(strlit "k")tag /\has_word t(strlit "go")(n2w 0) /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len) /\
(forall k w,k<>strlit "go" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(dispatch_trace s t node C N Path)as(Nz & _ & Run).
set(pre:=dispatch_locals s tag)in *.
assert(Np:has_word pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(invalidate_split_pool pre t h hp live kinds node C Pool In Np Run)as(P & Loc & Key).
pose proof(invalidate_reachable_block_table pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold has_word;rewrite Loc;reflexivity|split;[unfold has_word;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold has_word;rewrite Loc;exact(dispatch_word_local s tag k w Nk Ng W).
Qed.
End QbBA.

Module QbKd.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Import Qatb QDO QuI.
Import QbBA Qb0D.
Import QbQ.
Theorem normal_delete_row_dispatch {F}{origin:prog 64}(start s t:state 64 F) node:
code start=guest_table ->reached origin start erase_step s ->
has_word s(strlit "node")node ->node<>n2w 0 ->evaluate(erase_step,s)=(None,t) ->
exists u z,reached origin start kind_dispatch u /\
follows_route dispatch_path erase_step s kind_dispatch u /\evaluate(kind_dispatch,u)=(None,z) /\
t=leave_local(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(path_code _ _ C _ _ Site)as Cs.
destruct(seq_done _ _ _ _ E)as(mid & Reset & Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(assignment_state _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Nd:has_word entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node (n2w 0) Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>
pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(take_false _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Site Edge1) Edge2)as Next.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Next Choice)as(val & fin & Read & Inner & Body & ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in *;pose proof(dec_run (strlit "k") One _ p entry (ValWord tag) Read eq_refl)as Edge3 end.
destruct(seq_done _ _ _ _ Body)as(x & Reject & Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(reject_hash_normal pre x tag Cs ltac:(reflexivity) Reject)as(_ & ->).
destruct(seq_done _ _ _ _ Rest)as(u & W & Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity || exact Arm].
unfold dispatch_path;cbn [follows_route].
do 5 (eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End QbKd.

Module Qc8W.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Import Qatb QDO QuI.
Import QbBA Qb0D.
Theorem reached_extension_delete_dispatch {F}{origin:prog 64}(start row s t:state 64 F) h hp live kinds hdr node key level len top:
code start=guest_table ->reached origin start kind_dispatch s ->
follows_route dispatch_path erase_step row kind_dispatch s ->code row=guest_table ->
has_word row(strlit "node")node ->theWord(memory row node)=n2w 2 ->
has_word row(strlit "key")key ->has_word row(strlit "level")level ->has_word row(strlit "klen")len ->has_word row(strlit "top")top ->
split_path_pool row h hp live kinds ->live node ->w2n hdr<=w2n h ->sponge_block_table row hdr ->
evaluate(kind_dispatch,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")top) \/
(exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\push_cursor u top key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(delete_dispatch_pool_table row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind & Off & P & T & _ & Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _ (n2w 2)(n2w 1) Kind)as G1.
pose proof(branch_guard s _ (n2w 2)(n2w 2) Kind)as G2.
let q:=eval hnf in kind_dispatch in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(take_false _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(take_true _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(extension_delete_arm_cases start s t h hp live kinds hdr node seg sl key level len top C Arm P T
(Keep (strlit "node") _ ltac:(discriminate) ltac:(discriminate) Nd) Seg Sl
(Keep (strlit "key") _ ltac:(discriminate) ltac:(discriminate) K)(Keep (strlit "level") _ ltac:(discriminate) ltac:(discriminate) Lv)
(Keep (strlit "klen") _ ltac:(discriminate) ltac:(discriminate) Len) (Keep (strlit "top") _ ltac:(discriminate) ltac:(discriminate) Top) E)as[(R & Post & Tab & Loc)|(Fit & u & z & A & Post & Tab & N & Cursor & Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep (strlit "top") _ ltac:(discriminate) ltac:(discriminate) Top)]]]].
- right;exists u,z;auto 10.
Qed.
End Qc8W.

Module QctM.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Import Qatb QDO QuI.
Import QbBA Qb0D.
Import QbKd Qc8W.
Theorem extension_delete_row_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node key level len top:
code start=guest_table ->reached origin start erase_step s ->
has_word s(strlit "node")node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->has_word s(strlit "top")top ->
split_path_pool s h hp live kinds ->live node ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(erase_step,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")top) \/
(exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\push_cursor u top key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At N Nz Tag K Lv Len Top Pool In Low Table E.
pose proof(path_code _ _ C _ _ At)as Cs.
destruct(normal_delete_row_dispatch start s t node C At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(reached_extension_delete_dispatch start s u z h hp live kinds hdr node key level len top C Site Path Cs N Tag K Lv Len Top Pool In Low Table Run)as[(R & P & T & Off & End)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
- left;set(pre:=set_var(strlit "go")(ValWord(n2w 0))s).
split;[exact(leave_word pre z (strlit "k")(strlit "res") node ltac:(discriminate) R)|].
split;[exact P|split;[exact T|split;[exact(leave_word pre z (strlit "k")(strlit "go")(n2w 0) ltac:(discriminate) Off)|exact(leave_word pre z (strlit "k")(strlit "top")top ltac:(discriminate) End)]]].
- destruct(dispatch_trace s u node Cs N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node))) u node Cs (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(Same:memory u(node+n2w 40)%w=memory s(node+n2w 40)%w).
{ apply Away;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
rewrite Same in Fit;right;exists x,y;auto 10.
Qed.
End QctM.

Module QatI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import Qms QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import QmP QAW QA8 QBw Qnr Qax QeR QAk Qnv QbV Qp1.
Import QBE QyU QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QbgZ QaI Qag QbB Qi5 QgB Qci.
Import QCo QblX QbQ Qg7 QyV Qzk Qbi7 Qdk.
Import QCz QaT Qes.


Import QaW.
Import QIt.
Import QaiD Qab2 Qaez Qje QjG Qcc.
Import QXl.
Import QbuA Qaja.
Import QMX.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import QbxU QbxV Qat QaA.
Import QbFA QS9 QFt Q0u Qbdd Qadn QHf Q2c Qh9 QQ4 QvE QIk.
Import Qbot QcN.
Import Qatb QctM.
Definition matched_extension_push {F}{origin:prog 64}(start:state 64 F) h hp live kinds hdr node key level len:=
exists u z,reached origin start(allocating_push true)u /\split_path_pool u h hp live kinds /\
sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u (n2w 0) key level len /\evaluate(allocating_push true,u)=(None,z).
Theorem extension_root_descent {F}{origin:prog 64}(start s mid:state 64 F) h hp live kinds node hdr key level len:
code start=guest_table ->reached origin start(While descent_guard erase_step)(delete_start s) ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
(has_word mid(strlit "res")node /\split_path_pool mid h hp live kinds /\sponge_block_table mid hdr /\eval mid stack_guard=Some(ValWord(n2w 0))) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag N K Lv Len Run;set(entry:=delete_start s)in *.
assert(Top:has_word entry top_key(n2w 0))by reflexivity.
assert(Args:has_word(dec_clock entry)(strlit "node")node /\has_word(dec_clock entry)(strlit "key")key /\has_word(dec_clock entry)(strlit "level")level /\has_word(dec_clock entry)(strlit "klen")len).
{ unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Nd & Ky & Lvl & Ln).
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn [bool_decide]in Run.
destruct(clock entry=?0)eqn:B;[discriminate Run|apply N.eqb_neq in B].
destruct(evaluate(erase_step,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Go ltac:(discriminate) B))as Site.
destruct(extension_delete_row_cases start (dec_clock entry) u h hp live kinds hdr node key level len (n2w 0) C Site Nd Nz Tag Ky Lvl Ln Top Pool In Low Table Row)as[(R & P & T & Off & Stack)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
+ rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;left;split;[exact R|split;[exact P|split;[exact T|cbn[stack_guard run_guard eval];rewrite Stack;reflexivity]]].
+ right;split;[exact Fit|exists x,y;auto 8].
Qed.
End QatI.

Module QcKz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import Qms QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import QmP QAW QA8 QBw Qnr Qax QeR QAk Qnv QbV Qp1.
Import QBE QyU QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QbgZ QaI Qag QbB Qi5 QgB Qci.
Import QCo QblX QbQ Qg7 QyV Qzk Qbi7 Qdk.
Import QCz QaT Qes.


Import QaW.
Import QIt.
Import QaiD Qab2 Qaez Qje QjG Qcc.
Import QXl.
Import QbuA Qaja.
Import QMX.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import QbxU QbxV Qat QaA.
Import QbFA QS9 QFt Q0u Qbdd Qadn QHf Q2c Qh9 QQ4 QvE QIk.
Import Qbot QcN.
Import QctM.
Import QsH QatI.
Theorem extension_root_delete_body {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds node hdr key level len ret:
code start=guest_table ->reached origin start(function_body guestFn__mpt_delete_node_body)s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag Nd K Lv Len E.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(extension_root_descent start s u h hp live kinds node hdr key level len C Visit Low Table Pool In Nz Tag Nd K Lv Len D)as[(Res & P & T & Off)|Push];[|right;exact Push].
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn [evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))node ret Res E)as(-> & ->);left;auto.
Qed.
End QcKz.

Module QctN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import Qms QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import QmP QAW QA8 QBw Qnr Qax QeR QAk Qnv QbV Qp1.
Import QBE QyU QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QbgZ QaI Qag QbB Qi5 QgB Qci.
Import QCo QblX QbQ Qg7 QyV Qzk Qbi7 Qdk.
Import QCz QaT Qes.


Import QaW.
Import QIt.
Import QaiD Qab2 Qaez Qje QjG Qcc.
Import QXl.
Import QbuA Qaja.
Import QMX.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import QbxU QbxV Qat QaA.
Import QbFA QS9 QFt Q0u Qbdd Qadn QHf Q2c Qh9 QQ4 QvE QIk.
Import Qbot QcN.
Import QAw QsH QcKz QatI.
Lemma handled_call_clock {F} kind f args (s t:state 64 F):
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p [ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem extension_root_delete_wrapper {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds node hdr key level len ret:
code start=guest_table ->reached origin start delete_wrapper s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\path_returned_root t h node /\sponge_block_table t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros Cstart At Low Table Pool In Nz Tag Node K Lv Len E;pose proof(path_code _ _ Cstart _ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & _ & Mark & _ & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v & fin & Read & _ & Next & Body & ->);injection Read as <-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Visit:reached origin start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(handled_call_clock _ _ _ caller _ Try)]]]. }
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:has_word caller(strlit "key")key /\has_word caller(strlit "klen")len /\has_word caller(strlit "level")level).
{ unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc & Lc & Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:has_word entry(strlit "key")key /\has_word entry(strlit "level")level /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky & Lvl & Ln).
destruct(extension_root_delete_body start entry finish h hp live kinds node hdr key level len rv Cstart Visit Low Table Pool In Nz Tag N Ky Lvl Ln Inner)as[(-> & P & Ready)|Push];[|right;exact Push].
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")node) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))node ret Res Return) as(-> & ->).
left;split;[reflexivity|split].
- change(path_returned_root u h node);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom & _ & Endian & _).
assert(Own:path_returned_root done_ h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj P(or_intror In))).
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Own.
- change(sponge_block_table u hdr).
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End QctN.

Module Qavv.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF QbX QaV Qck QaP Qx3 Qan.
Import Qms QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import QmP QAW QA8 QBw Qnr Qax QeR QAk Qnv QbV Qp1.
Import QBE QyU QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.
Import QbgZ QaI Qag QbB Qi5 QgB Qci.
Import QCo QblX QbQ Qg7 QyV Qzk Qbi7 Qdk.
Import QCz QaT Qes.


Import QaW.
Import QIt.
Import QaiD Qab2 Qaez Qje QjG Qcc.
Import QXl.
Import QbuA Qaja.
Import QMX.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import QbxU QbxV Qat QaA.
Import QbFA QS9 QFt Q0u Qbdd Qadn QHf Q2c Qh9 QQ4 QvE QIk.
Import Qbot QcN.
Import Qs4 QctN QatI Qb72.
Definition indexed_extension_push {F}(s:state 64 F) h hdr node:=
exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\live node /\kinds node=extension_block /\matched_extension_push (origin:=setter_delete) s h hp live kinds hdr node key (n2w 0) len.
Theorem delete_extension_setter_cases {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->(path_replacement t h /\sponge_block_table t hdr) \/indexed_extension_push s h hdr node.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;
destruct(encoded_index_buffer s h Forest)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _).
rewrite Cell in R;injection R as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Pool:split_path_pool s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached setter_delete s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
cbn [OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky & Lv & Ln).
destruct(extension_root_delete_wrapper s entry z h hp live kinds node hdr key (n2w 0) len v (path_code _ _ (proj1 M) _ _ At) Visit Low Table Pool In Nz Tag N Ky Lv Ln Run)as[(-> & Ready & T)|(Fit & Push)].
- left;split;[|exact T];eapply(path_result_at_writeback _ h node);[| |exact Ready];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
- assert(Kind:kinds node=extension_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
right;exists key,len,hp,live,kinds;replace(len-n2w 0)%w with len in Fit by word_ring;auto 8.
Qed.
End Qavv.

Module Qavw.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfi Qat QgO Qax Qcs QaCA Qha QcP QQ Qeh.
Import Qasg QeR QaC.
Import Qnt QhX.
Import QZj Qae QGH.
Import Parameters.
Import alist.
Import QiY QaKl QaMY QZ Qnt Qat QaB.
Import Qxs.
Import QJ QU QdQ QaM QaI QbQ QaZ Qyp.
Import Qkn Qag Qcc QY Qg7.
Import Qatm Qash Qer.
Import Qyq Qaf.
Import QgJ Qi5 Qhg QcG Qli Qk2 Qje Qaw1 QQ QaF Qhm QjO.
Import Parameters.
Import QkQ Qgu Qfn QaI.
Import QaOK.
Import Qa2J Qa5t.
Import QaG QhA.
Import extra.

Import Qbrd QwN.
Import Qnv QgP.
Import QQr Qud.
Import QAk Qa6.
Definition extension_record_words (q parent node seg len:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(delete_ext_writes parent node seg len) /\a=(q+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(delete_ext_writes parent node seg len) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem allocated_extension_record_words {F}(s t:state 64 F) fp sp parent node seg len:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
evaluate(allocating_push true,s)=(None,t) ->exists q,
has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\holds(extension_record_words q parent node seg len)(memory t).
Proof.
intros C Sp Fp Range Top N S L E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "fr")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr"=k)in Eq;congruence|exact W]. }
destruct(ext_push_effect entry u q parent node seg len Q (Other top_key parent ltac:(discriminate) Top) (Other (strlit "node") node ltac:(discriminate) N) (Other (strlit "seg") seg ltac:(discriminate) S) (Other (strlit "sl") len ltac:(discriminate) L) Fill)as(G & New & Par & Stores).
exists q;split;[apply leave_word;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;rewrite read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qavw.

Module Qau3.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Import Qatb QDO QuI.
Import Q0u QS9 Qai Qavu Qavv QatI Qatp Qaud Qau2 Qau1 Qaja QfE.
Import Qavw Qvf.
Definition installed_extension_record {F}(u z:state 64 F) (hp node:word 64):=exists parent q sp seg sl,
has_word u top_key parent /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\has_word z top_key q /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q) /\w2n hp<=w2n q /\w2n q+40<=w2n sp /\
holds(extension_record_words q parent node seg sl)(memory z) /\
(forall lvl,has_word u(strlit "level")lvl ->has_word z(strlit "level")(lvl+sl)%w).
Definition indexed_extension_child {F}(s:state 64 F) h hdr node:=
exists key len hp live kinds u z child,
FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\
reached setter_delete s(allocating_push true)u /\evaluate(allocating_push true,u)=(None,z) /\
has_word u(strlit "node")node /\live node /\kinds node=extension_block /\
child=theWord(memory u(node+n2w 48)%w) /\has_word z(strlit "node")child /\live_child live child /\
split_path_pool z h hp live kinds /\sponge_block_table z hdr /\
(forall k l,split_buffer u h hp live kinds k l ->split_buffer z h hp live kinds k l) /\installed_extension_record u z hp node /\push_cursor u (n2w 0) key (n2w 0) len.
Theorem timed_indexed_extension_child {F}(start s t:state 64 F) h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start setter_delete s ->w2n hdr<=w2n h ->
evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->indexed_extension_push s h hdr node ->indexed_extension_child s h hdr node.
Proof.
intros M B Prior Saved Site Low E End (k & l & hp & live & kinds & Pair & Fit & In & Kind & u & z & At & Pool & Table & N & Cursor & Run).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Reach.
pose proof(reached_exit_clock _ _ _ _ At)as Bound;rewrite E in Bound;cbn [snd]in Bound.
pose proof(delete_push_arena_observer start u (allocating_push true) lower M B Prior Saved eq_refl Reach ltac:(lia))as Arenas.
destruct(extension_push_arena_frame start u z h hp live kinds hdr node M Arenas Reach N Pool Table Low Run)as(Post & T & Keep).
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & BoundHP & Floor & Order & _).
destruct Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);rewrite Hp in Heap;injection Heap as <-.
destruct(reached_push_top start u true M Reach)as(parent & Top).
destruct(reached_ext_push_fields start u node (proj1 M) Reach N)as(_ & seg & sl & S & L).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room.
pose proof(allocated_ext_selects_child u z node seg sl parent sp fp (path_code _ _ (proj1 M) _ _ Reach) Sp Fp Order Top N S L ltac:(lia) Run)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
destruct(allocated_extension_record_words u z fp sp parent node seg sl (path_code _ _ (proj1 M) _ _ Reach) Sp Fp Order Top N S L Run)as(q & TopZ & Gz & Lo & Hi & Words).
assert(Rec:installed_extension_record u z hp node).
{ exists parent,q,sp,seg,sl;split;[exact Top|split;[exact S|split;[exact L|split;[exact Sp|split;[exact TopZ|]]]]].
split;[rewrite Gz,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Hi|split;[exact Words|]]]].
intros lvl Lev;exact(ext_push_level u z lvl sl Lev L Run). }
exists k,l,hp,live,kinds,u,z,(theWord(memory u(node+n2w 48)%w)).
repeat first[assumption|reflexivity|split].
Qed.
Theorem timed_extension_delete_setter {F}(start s t:state 64 F) h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start setter_delete s ->has_word s(strlit "m")h ->has_word s(strlit "root")node ->
encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->
(path_replacement t h /\sponge_block_table t hdr) \/indexed_extension_child s h hdr node.
Proof.
intros M B Prior Saved At H R Forest Cell Nz Tag Low Table E Time.
destruct(delete_extension_setter_cases start s t h node hdr M B At H R Forest Cell Nz Tag Low Table E)as[Done|Push];[left;exact Done|].
right;exact(timed_indexed_extension_child start s t h hdr node lower M B Prior Saved At Low E Time Push).
Qed.
End Qau3.

Module Qc8X.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QkM.
Import Qs4 QhJ QaT Qes QaA.
Import Qanf Ql0 Qat QaB.
Import QaQB Qom.
Import QS9 QaSx.
Import QcN Qa33.
Theorem framed_matched_leaf_table (track:bool) {F}(s t:state 64 F) hdr h n ptr len ret:
code s=guest_table ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\path_returned_root t h n /\(index_table_frame track) t hdr.
Proof.
intros C Own Nz Tag Nd P L Low Table E.
destruct(matched_leaf_path_root s t h n ptr len ret C Own Nz Tag Nd P L E)as(R & After).
split;[exact R|split;[exact After|]].
destruct Own as(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _);[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
specialize(Above n In);pose proof(w2n_lt hp)as Limit.
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E)as(_ & G & Away).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qc8X.

Module Qc8Y.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QasS QcN.
Theorem framed_leaf_path_prefix_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Low Table E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Q3Q.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
assert(Tz:(index_table_frame track) after hdr).
{ apply((transport_index_table_frame track) s after hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals z=globals s);reflexivity|exact D|intros a _ _;change(memory z a=memory s a);rewrite(f_equal fst Obs:memory z=memory s);reflexivity]. }
apply((framed_leaf_split_binding_table track) start after u h hp live kinds ek el rk rl pl ptr size ret hdr M B Site (P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qc8Y.

Module Qb0F.
Import QaK7.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import Qadn QaQB Qa33 QsH QaM4 Qom QpJ.
Import Qc8X Qc8Y QcN.
Theorem framed_insert_stored_leaf_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Low Table E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w) as[ek] eqn:K;destruct(memory s(node+n2w 40)%w) as[el] eqn:L.
assert(Path:path_block(kinds node)) by(left;exact Kind).
assert(Old:split_buffer s h hp live kinds ek el) by(split;[eapply stored_graph_key;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na L A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached QG.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-;assert(Own:path_returned_root en h node) by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
exact(proj2(proj2((framed_matched_leaf_table track) en mid hdr h node ptr size ret C Own Nz Tag Nd P Ln Low Table Probe))).
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Tm:(index_table_frame track) mid hdr).
{ apply((transport_index_table_frame track) en mid hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact D|intros addr _ _;rewrite Mem;reflexivity]. }
apply((framed_leaf_path_prefix_table track) start mid z h hp live kinds ek el rk rl ptr size ret hdr M B Next (PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold has_word;rewrite Loc;assumption.
Qed.
End Qb0F.
