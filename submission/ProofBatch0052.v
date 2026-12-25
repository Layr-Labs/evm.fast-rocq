From Candidate Require Import ProofBatch0034 ProofBatch0036 ProofBatch0002 ProofBatch0004 ProofBatch0006 ProofBatch0010 ProofBatch0000 ProofBatch0021 ProofBatch0028 ProofBatch0011 ProofBatch0003 ProofBatch0050 ProofBatch0051 ProofBatch0014 ProofBatch0029 ProofBatch0025 ProofBatch0001 ProofBatch0024 ProofBatch0044 ProofBatch0027 ProofBatch0023 ProofBatch0007 ProofBatch0043 ProofBatch0032 ProofBatch0040 ProofBatch0045 ProofBatch0038 ProofBatch0048 ProofBatch0049 ProofBatch0039 ProofBatch0022 ProofBatch0012 ProofBatch0042 ProofBatch0037 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0041 ProofBatch0005 ProofBatch0020 ProofBatch0013 ProofBatch0015 ProofBatch0009 ProofBatch0035 ProofBatch0030.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qzc80.
Import Qz44f Qz4f9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qzc77 Qz8f3.
Theorem system_validation_table_frame_with_route {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz1e.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz1e.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High) Table;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(system_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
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
exists s;split;[exact(reached_trans _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|split;[intros;rewrite Mem;apply Cells;lia|]].
apply(sponge_block_table_frame b s hdr hdr Table (N.le_refl _));[|rewrite(proj2(path_mapped _ _ _ _ Mb To));exact(eq_sym(proj2 Mb))|intros;rewrite Mem;apply Cells;lia].
rewrite Gl;exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_is_valid_versioned_hashes,entry)(proj1 Mb) eq_refl _ _ Run).
Qed.

Theorem system_validation_table_frame {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz1e.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz1e.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) /\sponge_block_table s hdr.
Proof.
intros M V Sys Arenas Floor Tab.
destruct(system_validation_table_frame_with_route start b sys hdr M V Sys Arenas Floor Tab)
as(s & Reach & _ & Path & A & Credit & Si & Keep & Table).
exists s;exact(conj Reach(conj Path(conj A(conj Credit(conj Si(conj Keep Table)))))).
Qed.

Theorem system_validation_table {F}(start b sys:state 64 F)hdr:
mapped start ->reached Qz1e.entry_call start vvh_site b ->reached vvh_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->sponge_block_table b hdr ->
exists s,reached Qz1e.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros M V Sys A Floor Tab.
destruct(system_validation_table_frame start b sys hdr M V Sys A Floor Tab)as(t & Reach & Path & Arenas & Fw & _ & _ & Result);exists t;auto 8.
Qed.
End Qzc80.

Module Qzc81.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Theorem initialized_system_validation_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists s hdr,reached Qz1e.entry_call start validation_site s /\reached validation_site s (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\sponge_block_table s hdr.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_validated_header_return input ctxt s0 k sys D Sys)as(h & hdr & ret & fin & Bind & At & End & Floor & Produce).
specialize(Produce lower Cut Prior Saved).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
change(reached(Seq panLang.Skip block_hash_allocation)out (function_body guestFn_process_unchecked_system_transaction)sys)in End.
destruct(system_scan_sequence panLang.Skip block_hash_allocation out sys eq_refl eq_refl (proj1(path_mapped _ _ _ _ M At)) End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(system_versioned_table start out sys hdr lower M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At Hit) Next Floor Produce Prior Saved Cut)as(v & Visit & Rest & Av & Fv & Tv).
destruct(system_validation_table start v sys hdr M Visit Rest Av Fv Tv)as(last & Reach & Tail & A & F & T).
exists last,hdr;auto 8.
Qed.
End Qzc81.

Module Qzc82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz82 Qz55 Qz56 Qz16f Qz49 Qz170 Qz1 Qz41 Qz76.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz171.
Import Qz61e Qze3 Qz2ab Qz4a Qz61f.






Section Workspace.
Context {F:Type} (root:prog 64) (start:state 64 F) (ws:N).






End Workspace.
End Qzc82.

Module Qzc83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qz54 Qz49 Qzc7b.
Import Qzc7c.
Import Qzc7d Qzc75.
Import Qzc82 Qze1 Qzc7a.


Example digit_writer_keys f key:division_writer f=true ->List.In key buffer_globals ->preserves_key key 9 f=true.
Proof. unfold division_writer;intros A K;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst;
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.
End Qzc83.

Module Qzc84.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.

Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6 Qz3ab.
Import Qz8ec Qzbe7 Qz624.
Theorem state_init_after_digits {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs ws,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals t)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Proof.
intros M Base Zero Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_record_digit_workspace start u block_creation M Base Zero eq_refl Visit)as(ws & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ workspace_table_checked (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
End Qzc84.

Module Qzc85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Definition block_after_digits {F}(s:state 64 F):=exists bs ws,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)workspace_key=Some(ValWord ws) /\w2n ws+640<=w2n bs.
Theorem initialized_block_after_digits input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->block_after_digits st.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_digits start _ _ _ M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) E Run).
Qed.
Example validation_after_init_checked:
forallb(cut_entry tail_marker (before_call "validate_header") safe_before_init)(functions guestAst)=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker (before_call "validate_header") safe_before_init validation_site=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_validator_after_digits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start validation_site s ->block_after_digits s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qzc85.

Module Qzc86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3.
Lemma sponge_block_table_owner_frame {F}(s t:state 64 F)(bs hp next:word 64):
sponge_block_table s hp ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(owner & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Ptr Grow G Dom Mem;rewrite Ptr in B;injection B as <-.
exists bs,tab;split;[rewrite G;exact Ptr|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzc86.

Module Qzc87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc56 Qzc57 Qzc59 Qz1c2 Qz1c7 Qzc5b Qz3b8 Qz32b Qz26 Qz31b Qzf Qzc5a Qz2 Qz383.
Open Scope N_scope.
Import Qzc5c Qz4a6 Qz4f9.
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f.
Import Qz1c3 Qz362 Qz1c5.
Import Qz1c6 Qzc60 Qzc61 Qzc62 Qz2e9 Qz4fa Qzfc.
Import Qzc63 Qzc6f Qzc64 Qz837.
Import Qz1c Qze6 Qze0 Qz320 Qz55 Qz56 Qz3b8 Qzf7 Qz1.
Import Qze7 Qz2b5 Qz7 Qzc72 Qzc73 Qz41a Qzc71 Qz9f Qz2ef Qz2ac Qz76.
Import extra.
Import Qz907 Qz4f7 Qz414.
Import Qz679 Qz4f6 Qz42 Qz8c Qz197.
Import Qzc78 Qz389 Qz173 Qz67 Qz159 Qz904 Qz31b.
Import Qz64f Qz64e Qz54 Qz49 Qzc7b.
Import Qzc7c.
Import Qzc75.
Import Qze1 Qzc7a.
Import Qzc83 Qzc85 Qzc86 Qz8f3 Qz44f Qzc74 Qz17c Qzc7d Qzc82.
Definition header_digit_words {F}(s:state 64 F)(ws:word 64):=forall f (vs:list(panSem.v 64)) pc ls sh,division_writer f=true ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->forall u v rv,reached header_body s pc u ->evaluate(pc,u)=(Some(panSem.Return rv),v) ->
forall a,w2n ws+640<=w2n a ->memory v a=memory u a.


Theorem returning_validation_words {F}(s t:state 64 F)(hdr:word 64) ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\forall a,w2n ws+640<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Proof.
intros M Ptr Order Floor S Writes Run.
set(I:=fun u:state 64 F=>arena_pointers u hp fp sp /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=w2n hdr ->memory u a=memory s a).
assert(Writers:returning_frame_calls header_body s I division_writer).
{ intros f vs pc ls sh H L u v val R E (P & Sc & Old).
assert(Keys:forall key,List.In key buffer_globals ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)
by(intros key K;exact(Qz2b5.preserves_key_sound key 9 f (digit_writer_keys f key H K) vs pc ls sh L u v _ (path_code _ _ (proj1 M) _ _ R) E)).
unfold I,arena_pointers,keccak_scratch_layout in *;change(globals(state_frame v)) with(globals v).
rewrite !Keys by(simpl;auto 6);split;[exact P|split;[exact Sc|]].
intros a Low High;change(memory v a=memory s a);rewrite(Writes _ _ _ _ _ H L _ _ _ R E a ltac:(lia));exact(Old _ Low High). }
destruct installed_header_fee_prefix as(Route & Check).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root header_body s) Run)as(u & last & Path & Reach & _ & End).
destruct(fee_prefix_frame header_body s I (proj1 M) Writers _ _ _ _ Path (reached_root _ _) Check ltac:(unfold I;auto 6))as(Pu & Su & Old).
destruct(marked_validation_frame u last hp fp sp _ _ _ ret (path_mapped _ _ _ _ M Reach) Pu Order Su End)as(Pl & Sc & Keep).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End)as(z & Body & Data);rewrite Run in Body;injection Body as <-.
pose proof(f_equal snd Data)as G;change(globals t=globals last)in G.
pose proof(f_equal fst Data)as Mem;change(memory t=memory last)in Mem.
split;[exists hp;rewrite G;split;[exact(proj1 Pl)|split;[exact Floor|exact(proj1(proj2 Order))]]|].
intros a A Above U;rewrite Mem,Keep by lia;exact(Old a A U).
Qed.
Theorem returning_validation_table {F}(s t:state 64 F)hdr bs ws hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n ws+640<=w2n bs ->sponge_block_table s hdr ->
header_digit_words s ws ->evaluate(header_body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros M Ptr Order Floor S B Room Tab Writes Run.
destruct(returning_validation_words s t hdr ws hp fp sp ret M Ptr Order Floor S Writes Run)as(H & Keep).
split;[exact H|apply(sponge_block_table_owner_frame s t bs hdr hdr Tab B (N.le_refl _))].
- exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(header_body,s)(proj1 M) eq_refl _ _ Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct Tab as(bs' & tab & B' & Slot & Base & _);rewrite B in B';injection B' as <-.
intros a A U;apply Keep;lia.
Qed.
End Qzc87.

Module Qzc88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz362.
Import Qz1c6 Qzc75 Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Definition header_validation_mark:=before_call "validate_header".
Example early_validation_exclusion:forallb(excluded_entry header_validation_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_header_validation {F} a b(s u:state 64 F):code s=guest_table ->header_validation_mark(Seq a b)=false ->excludes_site header_validation_mark early_calls a=true ->
reached(Seq a b)s validation_site u ->exists t,evaluate(a,s)=(None,t) /\reached b t validation_site u.
Proof.
intros C Off Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[rewrite Eq in Off;discriminate Off|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_validation_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem header_validation_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached Qz1e.entry_call s validation_site u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x validation_site u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_header_validation first_initializer _ entry u C eq_refl eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_header_validation sha_start _ a u Ca eq_refl eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_header_validation sponge_start _ b u Cb eq_refl eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qzc88.

Module Qzc89.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Theorem initialized_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists en out hdr ws,reached Qz1e.entry_call start header_body en /\FLOOKUP(globals en)workspace_key=Some(ValWord ws) /\
reached Qz1e.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
(header_digit_words en ws ->allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr).
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_system_validation_table input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(initialized_validator_after_digits input ctxt s0 k s D Visit)as(bs & ws & B & W & Room).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1e.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
eexists en,_,hdr,ws;split;[exact At|split;[exact W|split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]]]].
intro Words;exact(returning_validation_table en mid hdr bs ws hp fp sp rv Ms P O Low Sc B Room T Words Body).
Qed.
End Qzc89.

Module Qzc8a.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.



















Definition scan_digit_address:=match digits_step with Seq(If(Cmp _ (panLang.Load _ a) _) _ _) _=>a|_=>Const(n2w 0) end.
End Qzc8a.

Module Qzc8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition lower_frame {F} key limit p:=forall(s t:state 64 F) base r,
mapped s ->has_word s key base ->w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.

Fixpoint lower_check key (leaf:prog 64->bool) (pure:mlstring->bool) (p:prog 64) :=
if leaf p then true else match p with
| Seq h t=>framed key h && lower_check key leaf pure h && lower_check key leaf pure t
| If _ a b=>lower_check key leaf pure a && lower_check key leaf pure b
| Dec k _ _ t=>negb(bool_decide(key=k)) && lower_check key leaf pure t
| DecCall k _ f _ t=>negb(bool_decide(key=k)) && pure f && lower_check key leaf pure t
| _=>false end.

Lemma lower_check_sound {F} key limit leaf pure :
(forall p,leaf p=true ->@lower_frame F key limit p) ->
@read_env F pure -> forall p,lower_check key leaf pure p=true ->@lower_frame F key limit p.
Proof.
intros Leaf Pure p;induction p;intro Q;cbn [lower_check] in Q;
match type of Q with context [if leaf ?x then _ else _] =>
destruct(leaf x) eqn:B;[exact(Leaf _ B)|] end;try discriminate Q.
all:intros st t base r M K Room E a Low;apply andb_true_iff in Q as (First & Last);
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;reflexivity];match type of E with context [if ?b then _ else _]=>destruct b end;[|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:Sub;injection E as <- <-.
apply Bool.negb_true_iff in First;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
match type of Sub with evaluate(_,?entry)=_=>eapply(IHp Last entry _ base _ M ltac:(unfold has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room Sub _ Low) end.
- apply andb_true_iff in First as (Slot & Head).
destruct(evaluate(p1,st)) as [o u] eqn:H.
pose proof(IHp1 Head _ _ _ _ M K Room H a Low) as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 Last u t base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold has_word;rewrite(framed_sound _ _ Slot _ _ _ H Logic.I);exact K) Room E a Low);exact Mem.
- destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- apply andb_true_iff in First as (Diff & Ok).
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as [o u] eqn:H.
pose proof(Pure _ Ok _ _ _ _ L (set_locals ls(dec_clock st)) _ _ (proj1 M) H) as Data.
assert(Mem:memory u=memory st) by exact(f_equal fst Data).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;apply equal_f;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;apply equal_f;exact Mem].
destruct(evaluate(p,_)) as [o vstate] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?entry)=_=>set(child:=entry) in * end.
apply Bool.negb_true_iff in Diff;assert(Ne:key<>m) by (intro Eq;assert(Bb:bool_decide(key=m)=true) by (apply bool_decide_spec;exact Eq);congruence).
change(memory vstate a=memory st a);rewrite(IHp Last child vstate base _ (mapped_preserved _ _ _ _ H M) ltac:(unfold child,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K) Room T a Low);apply equal_f;exact Mem.
Qed.
End Qzc8b.

Module Qzc8c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18 Qzc8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition pt:=strlit "pt".
Definition infinity_call:prog 64:=Call (Some(None,None)) (strlit "ec_set_infinity") [Var Local pt].
Lemma infinity_call_frame {F}:@lower_frame F pt 95 infinity_call.
Proof.
intros s t base r M K Room E a Low.
unfold infinity_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E.
unfold has_word in K;rewrite K in E;cbn [option.OPTION_BIND] in E.
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
assert(D:FLOOKUP guest_table(strlit "ec_set_infinity")=Some([(pt,One)],(function_body guestFn_ec_set_infinity,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test eqn:Shapes end.
2:discriminate L.
injection L as <- <- <-.
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(_, _)) as [o u] eqn:H.
match type of H with evaluate(_,?entry)=_=>set(child:=entry) in * end.
assert(P:has_word child pt base) by (unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(point_initialiser_frame _ child u base o (or_introl eq_refl) M P ltac:(lia) H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Definition is_infinity_call (p:prog 64):=match p with
|Call(Some(None,None)) f [Var Local k]=>bool_decide(f=strlit "ec_set_infinity") && bool_decide(k=pt)
|_=>false end.
Lemma is_infinity_call_spec p:is_infinity_call p=true ->p=infinity_call.
Proof.
destruct p;cbn [is_infinity_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x [|y ys]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Definition point_leaf (p:prog 64):bool :=
stores_at_offsets pt 95 p || (is_infinity_call p || arithmetic_body(arithmetic_function 5)p).
Lemma point_leaf_sound {F} p:point_leaf p=true ->@lower_frame F pt 95 p.
Proof.
unfold point_leaf;intros H;apply Bool.orb_true_iff in H as [Stores|Other].
- exact(stores_at_offsets_preserve_below pt 95 p Stores).
- apply Bool.orb_true_iff in Other as [I|Pure].
+ apply is_infinity_call_spec in I;subst p;apply infinity_call_frame.
+ intros s t base r M K Room E a Low.
exact(f_equal (fun x=>fst x a) (arithmetic_body_sound _ (@arithmetic_functions_sound F 5) _ Pure _ _ _ (proj1 M) E)).
Qed.
Theorem ec_double_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_double).
Proof.
apply(lower_check_sound pt 95 point_leaf (arithmetic_function 5) (@point_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
End Qzc8c.

Module Qzc8d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz42 Qz55 Qz82 Qz708 Qz18 Qzc8b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzc8c.
Definition point_call_contract {F} f :=
forall (base:word 64) vs body ls sh,lookup_code guest_table f (ValWord base::vs)=Some(body,(ls,sh)) ->
FLOOKUP ls pt=Some(ValWord base) /\ @lower_frame F pt 95 body.
Lemma forwarded_point {F} key f es : @point_call_contract F f ->
@lower_frame F key 95 (Call(Some(None,None))f (Var Local key::es)).
Proof.
intros Fn s t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval] in E;unfold has_word in K;rewrite K in E.
cbn [option.OPTION_BIND] in E;destruct(OPT_MMAP(eval s) es) as [vs|];[|injection E as <- <-;reflexivity].
cbn [option.OPTION_BIND] in E;rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock s=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:H;destruct(Fn _ _ _ _ _ L) as (Ptr & Frame).
pose proof(Frame (set_locals ls(dec_clock s)) u base o M Ptr Room H a Low) as Keep.
destruct o as [res|];[destruct res|];try destruct(negb _);injection E as <- <-;exact Keep.
Qed.

Lemma point_dispatch f params (b:prog 64) rt:
FLOOKUP guest_table f=Some(params,(b,rt)) ->forall (vs:list(v 64)) body ls sh,
lookup_code guest_table f vs=Some(body,(ls,sh)) ->
body=b /\ ls=(FEMPTY |++ list.ZIP (List.map fst params,vs)).
Proof.
intros D vs body ls sh L;unfold lookup_code in L;rewrite D in L.
match type of L with (if ?test then _ else _)=_=>destruct test end;[injection L as <- <- <-;auto|discriminate].
Qed.
Definition second_stage_point f:=bool_decide(f=strlit "ec_double") || bool_decide(f=strlit "ec_set_affine").
Lemma second_stage_contract {F} f:second_stage_point f=true ->@point_call_contract F f.
Proof.
intros Ok base vs body ls sh L;apply Bool.orb_true_iff in Ok as [Double|Affine].
- apply bool_decide_spec in Double;subst f.
assert(D:FLOOKUP guest_table(strlit "ec_double")=Some([(pt,One)],(function_body guestFn_ec_double,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split;[destruct vs;cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|apply ec_double_frame].
- apply bool_decide_spec in Affine;subst f.
set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP guest_table(strlit "ec_set_affine")=Some([(pt,One);(strlit "x",wide);(strlit "y",wide)],(function_body guestFn_ec_set_affine,One))) by (vm_compute;reflexivity).
destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as (-> & ->).
split.
+ destruct vs as [|v [|w rest]];cbn [list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+ intros s t ptr r M K Room E a Low;eapply (point_initialiser_frame _ _ _ _ _ (or_intror eq_refl));eassumption || lia.
Qed.

Definition forwarded_call (p:prog 64):=match p with
|Call(Some(None,None)) f (Var Local k::es)=>bool_decide(k=pt) && second_stage_point f
|_=>false end.
Lemma forwarded_call_sound {F} p:forwarded_call p=true ->@lower_frame F pt 95 p.
Proof.
destruct p;cbn [forwarded_call];try discriminate.
destruct o as [[[dest|][handler|]]|];try discriminate.
destruct l as [|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as (K & Ok);apply bool_decide_spec in K;subst;apply forwarded_point,second_stage_contract,Ok.
Qed.
Definition affine_leaf p:=point_leaf p || forwarded_call p.
Lemma affine_leaf_sound {F} p:affine_leaf p=true ->@lower_frame F pt 95 p.
Proof. intro H;apply Bool.orb_true_iff in H as [A|B];[apply point_leaf_sound,A|apply forwarded_call_sound,B]. Qed.
Theorem ec_add_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_add_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 5) (@affine_leaf_sound F) (@arithmetic_functions_sound F 5)).
vm_compute;reflexivity.
Qed.
Theorem ec_to_affine_frame {F}:@lower_frame F pt 95 (function_body guestFn_ec_to_affine).
Proof.
apply(lower_check_sound pt 95 affine_leaf (arithmetic_function 7) (@affine_leaf_sound F) (@arithmetic_functions_sound F 7)).
vm_compute;reflexivity.
Qed.
End Qzc8d.

Module Qzc8e.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Definition order_header:=Seq pack_digits scan_pair.



Definition workspace_address (off:N):exp 64:=Op asm.Add[Var Global(strlit "u256_ws");Const(n2w off)].
Lemma workspace_address_eval {F} (s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->
eval s(workspace_address off)=Some(ValWord(ws+n2w off)%w).
Proof.
intros W;cbn [workspace_address eval OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w));rewrite(proj1 lemmas.WORD_ADD_0);reflexivity.
Qed.
End Qzc8e.

Module Qzc8f.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qzc8a Qz55 Qz56 Qz42 Qz13.
Import lemmas.
Definition digit_slot(base:word 64)(i:N):=(base+n2w(8*i))%w.
Lemma scan_digit_at {F}(s:state 64 F) base i:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
eval s scan_digit_address=Some(ValWord(digit_slot base i)).
Proof.
intros B P Num;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
cbn [scan_digit_address digits_step function_body guestFn_digits_len body eval OPT_MMAP];rewrite P,Num;reflexivity.
Qed.
Lemma positive_digit_step {F}(s:state 64 F) base i w:
i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w(i+1)) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digits_step,s)=(Some(panSem.Return(ValWord(n2w(i+1)))),empty_locals s).
Proof.
intros B P Num Dom Cell Nz;pose proof(scan_digit_at s base i B P Num) as A.
assert(Read:eval s(panLang.Load One scan_digit_address)=Some(ValWord w)).
{ cbn [eval];rewrite A;cbn [ValWord is_wf_shape];unfold mem_load;cbn [mem_load_f ValWord];destruct(classical_dec (pred_set.IN (digit_slot base i) (memaddrs s))) as[In|Out];[rewrite Cell;reflexivity|contradiction]. }
change digits_step with (Seq(If(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))(panLang.Return(Var Local(strlit "n")))Skip)(subtract_one(strlit "n"))).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _));cbn [evaluate_body].
assert(Test:eval s(Cmp asm.NotEqual (panLang.Load One scan_digit_address)(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ remember(panLang.Load One scan_digit_address) as expr in Read |- *;cbn [eval];rewrite Read;cbn [ValWord asm.word_cmp];rewrite bool_decide_eq_false_2 by exact Nz;reflexivity. }
rewrite Test,(evaluate_eqn(panLang.Return _));cbn [evaluate_body eval];rewrite Num;reflexivity.
Qed.
Definition digit_loop:=While(positive_guard(strlit "n"))digits_step.
Lemma scan_cannot_pass_digit {F}(s t:state 64 F) base i w n r:
code s=guest_table ->i<8 ->i<w2n n ->has_word s(strlit "p")base ->has_word s(strlit "n")n ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(digit_loop,s)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->
exists k,r=Some(panSem.Return(ValWord k)) /\i<w2n k.
Proof.
remember(clock s) as c;revert s n Heqc;induction c as[c IH] using(well_founded_induction N.lt_wf_0).
intros s n -> C B Above P Num Dom Cell Nz E OK.
assert(G:eval s(positive_guard(strlit "n"))=Some(ValWord(n2w 1))).
{ cbn [positive_guard eval];rewrite Num;cbn [ValWord asm.word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0.
destruct(N.ltb_spec 0 (w2n n));[reflexivity|lia]. }
unfold digit_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G,fix_clock_evaluate in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:Cl;[injection E as <- <-;destruct OK as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Cl].
destruct(evaluate(digits_step,dec_clock s)) as[[x|] u] eqn:Step.
- destruct(digits_step_exit (dec_clock s) u n x Num Step) as[->| ->];injection E as <- <-;[exists n;auto|destruct OK as[Bad|[v Bad]];discriminate].
- assert(Next:i+1<w2n n).
{ destruct(N.eq_dec (i+1)(w2n n)) as[Eq|Diff];[|lia].
assert(Slot:has_word (dec_clock s)(strlit "n")(n2w(i+1))) by(rewrite Eq,n2w_w2n;exact Num).
rewrite(positive_digit_step (dec_clock s) base i w B P Slot Dom Cell Nz) in Step;discriminate. }
pose proof(digits_effect (dec_clock s) n Num) as Delta;rewrite Step in Delta.
pose proof(evaluate_clock _ _ _ _ Step) as Time;change(clock u<=clock s-1) in Time.
apply(IH (clock u) ltac:(lia) u (n-n2w 1)%w eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Step) C) B).
+ rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n n);lia].
+ unfold has_word;rewrite(framed_sound (strlit "p") digits_step eq_refl _ _ _ Step Logic.I);exact P.
+ exact Delta.
+ rewrite(proj1(evaluate_invariants _ _ _ _ Step));exact Dom.
+ pose proof(read_only_sound no_reads no_reads_sound digits_step eq_refl (dec_clock s) u _ C Step) as Pure.
rewrite(f_equal fst Pure:memory u=memory (dec_clock s));exact Cell.
+ exact Nz.
+ exact E.
+ exact OK.
Qed.
Theorem nonzero_packed_length {F}(s t:state 64 F) base i w ret:
code s=guest_table ->i<8 ->has_word s(strlit "p")base ->has_word s(strlit "n")(n2w 8) ->
memaddrs s(digit_slot base i) ->memory s(digit_slot base i)=panSem.Word w ->w<>n2w 0 ->
evaluate(function_body guestFn_digits_len,s)=(Some(panSem.Return ret),t) ->
exists k,ret=ValWord k /\ i<w2n k<=8.
Proof.
intros C B P Num Dom Cell Nz Run.
destruct(digits_length_result s t (n2w 8) ret Num Run) as(k & -> & Hi).
exists k;split;[reflexivity|split;[|exact Hi]].
change(function_body guestFn_digits_len) with (Seq digit_loop (panLang.Return(Const(n2w 0)))) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(digit_loop,s)) as[[r|] u] eqn:L.
- injection Run as -> ->.
destruct(scan_cannot_pass_digit s t base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_intror(ex_intro _ _ eq_refl))) as(v & [= ->] & V);exact V.
- destruct(scan_cannot_pass_digit s u base i w (n2w 8) _ C B B P Num Dom Cell Nz L (or_introl eq_refl)) as(v & Bad & _);discriminate.
Qed.
End Qzc8f.

Module Qzc90.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qzc8a Qz55 Qz56 Qz42 Qz13.
Import lemmas.
Import Qzc8f Qz4a.
Definition packed_rhs i:exp 64:=let limb:=RField (i/2)(Var Local(strlit "a")) in
if N.odd i then panLang.Shift ast.Lsr limb (Const(n2w 32)) else Op asm.And [limb;Const(n2w 4294967295)].
Definition lane_mark i(p:prog 64):=match p with Seq(Store a _) _=>match fixed_offset(strlit "p")a with Some off=>off=?8*i|_=>false end|_=>false end.
Lemma pack_lane_schema i:i<8 ->exists a tail offsets,
prefix_target(lane_mark i)[strlit "p";strlit "a"](function_body guestFn_u256_to_digits)=Some(Seq(Store a(packed_rhs i))tail) /\
fixed_offset(strlit "p")a=Some(8*i) /\fixed_stores(strlit "p")tail=Some offsets /\
forallb(fun j=> (8*i<?j) && (j<=?56))offsets=true.
Proof.
intro B;assert(i=0 \/i=1 \/i=2 \/i=3 \/i=4 \/i=5 \/i=6 \/i=7) by lia.
destruct H as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];eexists; eexists;eexists;repeat split;reflexivity.
Qed.
Theorem packed_digit_written {F}(s t:state 64 F) base i w ret:
i<8 ->w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->eval s(packed_rhs i)=Some(ValWord w) ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w.
Proof.
intros B Room Base Value Run;destruct(pack_lane_schema i B) as(a & tail & offsets & Route & Addr & Stores & More).
destruct(checked_prefix_path _ _ _ _ Route _ _ _ _ _ (reached_root _ s) Run) as(u & last & Path & R & Slots & End).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(orig & Total & Same);rewrite Run in Total;injection Total as <-.
destruct(return_after_store _ _ _ _ _ _ End) as(z & Write & Tail).
assert(P:has_word u(strlit "p")base) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Base).
assert(A:eval u(packed_rhs i)=Some(ValWord w)).
{ unfold packed_rhs in *;destruct(N.odd i);cbn [eval OPT_MMAP] in Value |- *;rewrite(Slots _ (or_intror(or_introl eq_refl)));exact Value. }
destruct(stored_word _ _ _ _ _ _ (fixed_address _ _ _ _ _ Addr P) A Write) as(Dom & Written & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-(reached_domain _ _ _ _ R);exact Dom|].
rewrite(f_equal fst Same:memory t=memory last).
assert(Pz:has_word z(strlit "p")base) by(unfold has_word;rewrite(framed_sound (strlit "p")(Store a(packed_rhs i)) eq_refl _ _ _ Write Logic.I);exact P).
rewrite(fixed_stores_sound _ _ _ Stores z last base (digit_slot base i) (Some(panSem.Return ret)) Pz);[exact Written| |exact Tail].
intros j In Eq;apply forallb_forall with (x:=j) in More;[|exact In];apply andb_true_iff in More as(Lt & Le);apply N.ltb_lt in Lt;apply N.leb_le in Le.
apply(f_equal w2n) in Eq;unfold digit_slot in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qzc90.

Module Qzc91.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qzc8a Qz55 Qz56 Qz42 Qz13.
Import lemmas.
Import Qzc8f Qzc90.
Definition limb_field j:=RField j (Var Local(strlit "a")):exp 64.
Lemma limb_halves {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->
eval s(packed_rhs(2*j))=Some(ValWord(n2w(w2n x mod 2^32))) /\
eval s(packed_rhs(2*j+1))=Some(ValWord(word_lsr x 32)).
Proof.
intros B V;assert(Shape:packed_rhs(2*j)=Op asm.And[limb_field j;Const(n2w 4294967295)] /\packed_rhs(2*j+1)=panLang.Shift ast.Lsr (limb_field j)(Const(n2w 32))).
{ assert(j=0 \/j=1 \/j=2 \/j=3) by lia;destruct H as[->|[->|[->| ->]]];split;reflexivity. }
destruct Shape as[-> ->];split;cbn [eval OPT_MMAP];rewrite V;[|reflexivity].
change(Some(ValWord(word_and x(n2w 4294967295)))=Some(ValWord(n2w(w2n x mod 2^32)))).
unfold word_and;change(w2n(n2w 4294967295:word 64)) with (N.ones 32);rewrite N.land_ones;reflexivity.
Qed.
Lemma nonzero_limb_has_digit {F}(s:state 64 F) j x:j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
exists i w,i<8 /\eval s(packed_rhs i)=Some(ValWord w) /\w<>n2w 0.
Proof.
intros J E Nz;destruct(limb_halves s j x J E) as(Low & High).
destruct(decide(n2w(w2n x mod 2^32)=n2w 0:>word 64)) as[Z|N].
- exists (2*j+1),(word_lsr x 32);split;[lia|split;[exact High|]];intro Hz.
apply(f_equal w2n) in Z,Hz;rewrite w2n_lsr in Hz;change(w2n(n2w 0:word 64)) with 0 in Z,Hz.
rewrite w2n_n2w,N.mod_small in Z by (pose proof(N.mod_lt (w2n x)(2^32) ltac:(discriminate));change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in *;lia).
pose proof(N.div_mod (w2n x)(2^32) ltac:(discriminate)) as Parts;apply Nz;rewrite <-(n2w_w2n x) at 1;f_equal;lia.
- exists(2*j),(n2w(w2n x mod 2^32));split;[lia|auto].
Qed.
Theorem nonzero_packed_divisor {F}(s t:state 64 F) base j x ret:
j<4 ->eval s(limb_field j)=Some(ValWord x) ->x<>n2w 0 ->
w2n base+64<=dimword 64 ->has_word s(strlit "p")base ->
evaluate(function_body guestFn_u256_to_digits,s)=(Some(panSem.Return ret),t) ->
exists i w,i<8 /\memaddrs t(digit_slot base i) /\memory t(digit_slot base i)=panSem.Word w /\w<>n2w 0.
Proof.
intros J E Nz Room P Run;destruct(nonzero_limb_has_digit s j x J E Nz) as(i & w & B & Value & Nonzero).
destruct(packed_digit_written s t base i w ret B Room P Value Run);exists i,w;auto.
Qed.
End Qzc91.

Module Qzc92.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Definition divisor_nonzero {F}(s:state 64 F) key:=exists j x,j<4 /\eval s(RField j(Var Local key))=Some(ValWord x) /\x<>n2w 0.
End Qzc92.

Module Qzc93.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Definition divisor_wrapper:=function_body guestFn_u256_divmod.
Definition divisor_zero_guard:=match divisor_wrapper with Seq g _=>g|_=>panLang.Skip end.
Definition input_limb i:exp 64:=RField i (Var Local(strlit "b")).
Lemma passed_divisor_guard {F}(s t:state 64 F):
evaluate(divisor_zero_guard,s)=(None,t) ->divisor_nonzero s(strlit "b").
Proof.
change divisor_zero_guard with (If(Cmp asm.Equal (Op asm.Or [input_limb 0;input_limb 1;input_limb 2;input_limb 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(input_limb 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(input_limb 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(input_limb 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(input_limb 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct [panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex) end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
End Qzc93.

Module Qzc94.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Definition packed_call_site:=match find_binding(strlit "r")divisor_wrapper with Some q=>q|_=>panLang.Skip end.
Definition packed_call_marker(p:prog 64):=match p with DecCall k _ f [_;Const w;Var Local b] _=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(k=strlit "r") &&bool_decide(b=strlit "b") &&bool_decide(w=n2w 8)|_=>false end.
Definition wrapper_route:=[seq_second;binding_tail;seq_second;seq_second;declaration_tail;seq_second].
Example reached_pack_route:unique_route wrapper_route packed_call_marker divisor_wrapper packed_call_site /\
slot_route(strlit "b")wrapper_route divisor_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_denominator_nonzero {F}(start s:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start packed_call_site s ->divisor_nonzero s(strlit "b").
Proof.
intros C At;destruct reached_pack_route as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At) as(v & V & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path) as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(divisor_zero_guard,v)=(None,u)) by(inversion Edge;subst;assumption).
destruct(passed_divisor_guard _ _ Selected) as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn [eval] in D |- *;rewrite Same;exact D|exact X]].
Qed.
End Qzc94.

Module Qzc95.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qz64 Qz19 Qz82 Qz55 Qz42 Qz41 Qz50 Qz1c Qz44 Qz13 Qz378.
Local Lemma normal_binding_shape {F} key sh f es tail (s t:state 64 F) vs pc ls rt val mid:
evaluate(DecCall key sh f es tail,s)=(None,t) ->OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh.
Proof.
intros R Args L D;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite Args,L in R;destruct(clock s=?0);[discriminate R|].
rewrite fix_clock_evaluate,D in R;destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as(X & _);apply bool_decide_spec in X;exact X|discriminate R].
Qed.
Definition quotient_cell(q j:word 64):=indexed_word q j 8.
Theorem short_round_frame {F}(s t:state 64 F) q j:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->0<w2n j ->
evaluate(Seq(subtract_one(strlit "j"))short_division_rest,s)=(None,t) ->
has_word t(strlit "j")(j-n2w 1)%w /\has_word t(strlit "q")q /\
(exists k,has_word t(strlit "k")k) /\
forall addr,addr<>quotient_cell q (j-n2w 1)%w ->memory t addr=memory s addr.
Proof.
intros C Q J Pos Run;destruct(seq_done _ _ _ _ Run) as(u & Sub & Rest).
pose proof(countdown_running (strlit "j") short_division_rest s t j None eq_refl J Run (or_introl eq_refl)) as Jt.
destruct(assignment_state _ _ _ _ Sub) as(value & Read & ->).
pose proof(subtract_state (strlit "j") s j J) as Ju;rewrite Sub in Ju.
set(u:=set_var(strlit "j")value s) in *.
assert(Qu:has_word u(strlit "q")q) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q).
destruct(normal_bind _ _ _ _ _ _ _ Rest) as(vs & pc & ls & rt & val & z & end_ & Args & L & D & Tail & ->).
assert(Shape:shape_of val=Comb[One;One]) by(eapply normal_binding_shape;[exact Rest|exact Args|exact L|exact D]).
destruct(shaped_pair val Shape) as[a [b ->]].
assert(Pure:memory_globals z=memory_globals u).
{ exact(arithmetic_functions_sound 5 (strlit "div64by32") ltac:(vm_compute;reflexivity) vs pc ls rt ltac:(rewrite <-C;exact L) (set_locals ls(dec_clock u)) z _ C D). }
lazymatch type of Tail with evaluate(_,?en)=_=>set(en_:=en) in * end.
destruct(seq_done _ _ _ _ Tail) as(v & Store & Assign).
assert(Qe:has_word en_(strlit "q")q /\has_word en_(strlit "j")(j-n2w 1)%w) by(unfold en_,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Pair:FLOOKUP(locals en_)(strlit "qr")=Some(panSem.RStruct[ValWord a;ValWord b])) by(unfold en_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:eval en_(RField 0(local_arg "qr"))=Some(ValWord a)) by(cbn [local_arg eval];rewrite Pair;reflexivity).
destruct(stored_word _ _ _ _ _ _ (indexed_eval en_ (strlit "q")(strlit "j") q (j-n2w 1)%w 8 (proj1 Qe)(proj2 Qe)) A Store) as(_ & _ & Frame).
destruct(assignment_state _ _ _ _ Assign) as(k & K & ->).
assert(Pv:FLOOKUP(locals v)(strlit "qr")=FLOOKUP(locals en_)(strlit "qr")) by(lazymatch type of Store with evaluate(?cmd,_)=_=>exact(framed_sound (strlit "qr") cmd eq_refl _ _ _ Store Logic.I) end).
cbn [local_arg eval] in K;rewrite Pv,Pair in K;injection K as <-.
split;[exact Jt|split].
- unfold has_word;rewrite(framed_sound (strlit "q") (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl _ _ _ Run Logic.I);exact Q.
- split;[exists b;unfold has_word,leave_local;cbn [set_var set_locals locals];rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;reflexivity|].
intros addr Sep;change(memory v addr=memory s addr);rewrite Frame by exact Sep;change(memory z addr=memory s addr);rewrite(f_equal fst Pure:memory z=memory u);reflexivity.
Qed.
End Qzc95.

Module Qzc96.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qz64 Qzc6f Qz82 Qz55 Qz42 Qz41 Qz50 Qz1c Qz44 Qz13 Qz378.
Import Qz76f Qzc95 Qz5f3 Qz73.
Import lemmas.
Lemma quotient_address_below q j addr:w2n q+8*w2n j+8<=w2n addr -> quotient_cell q j<>addr.
Proof.
intros Hi Eq;pose proof(w2n_lt addr) as Fit;pose proof(array_slot_number q (w2n j) ltac:(lia)) as Pos.
rewrite n2w_w2n in Pos;unfold quotient_cell in Eq;rewrite Eq in Pos;lia.
Qed.
Theorem short_loop_above {F}(s t:state 64 F) q j k addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "j")j ->has_word s(strlit "k")k ->
w2n q+8*w2n j<=w2n addr ->evaluate(short_division_loop,s)=(None,t) ->
(exists kw,has_word t(strlit "k")kw) /\memory t addr=memory s addr.
Proof.
remember(clock s) as fuel;revert s j k Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s j k -> C Q J K Room Run.
change short_division_loop with (While(positive_guard(strlit "j"))(Seq(subtract_one(strlit "j"))short_division_rest)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s _) as[[[v]| |]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:Active;[|injection Run as <-;split;[eauto|reflexivity]].
apply Bool.negb_true_iff in Active;destruct(positive_guard_word _ _ _ G ltac:(intro Eq;subst v;discriminate Active)) as(w & Slot & Pos).
unfold has_word in Slot;rewrite J in Slot;injection Slot as <-.
destruct(clock s=?0) eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(Seq _ _,dec_clock s)) as[[r|]u] eqn:Body.
- pose proof(byte_flow_sound (Seq(subtract_one(strlit "j"))short_division_rest) eq_refl (dec_clock s) u _ Body) as Flow;destruct r;try contradiction;discriminate Run.
- destruct(short_round_frame (dec_clock s) u q j C Q J Pos Body) as(Ju & Qu & (kw & Ku) & W).
assert(Decr:w2n(j-n2w 1)%w=w2n j-1) by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n j);lia]).
pose proof(evaluate_clock _ _ _ _ Body) as Time;change(clock u<=clock s-1) in Time.
destruct(IH (clock u) ltac:(lia) u (j-n2w 1)%w kw eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body)C) Qu Ju Ku ltac:(lia) Run) as(Out & Mem).
split;[exact Out|rewrite Mem;apply W;intro Eq;apply(quotient_address_below q (j-n2w 1)%w addr ltac:(lia));symmetry;exact Eq].
Qed.
End Qzc96.

Module Qzc97.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qz64 Qz19 Qz82 Qz55 Qz42 Qz41 Qz50 Qz1c Qz44 Qz13 Qz378.
Import Qz2ac Qzc96 Qz5f3 Qz4d Qz4f7.
Lemma short_case_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(short_case,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Q Rem M Above Sep E;destruct(returned_decl _ _ _ _ _ _ _ E) as(d & z & _ & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(k & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
destruct(returning_sequence short_assign _ h last ret eq_refl Body) as(b & Init & Tail).
destruct(assignment_state _ _ _ _ Init) as(val & V & ->).
assert(val=ValWord m) by(unfold short_assign in *;cbn [eval local_arg] in V;unfold h in V;cbn [locals set_var set_locals] in V;rewrite !FLOOKUP_UPDATE,M in V;injection V as <-;reflexivity).
subst val;set(b:=set_var(strlit "j")(ValWord m)h) in *.
destruct(seq_return_after short_division_loop short_finish b last ret (fun a z v E=>byte_flow_sound short_division_loop eq_refl a z _ E) Tail) as(u & Loop & End).
assert(Slots:has_word b(strlit "q")q /\has_word b(strlit "r")r /\has_word b(strlit "j")m /\has_word b(strlit "k")(n2w 0)) by(unfold b,h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Qb & Rb & Jb & Kb).
destruct(short_loop_above b u q m (n2w 0) addr C Qb Jb Kb Above Loop) as((kw & Ku) & Mem).
assert(Ru:has_word u(strlit "r")r) by(unfold has_word;rewrite(framed_sound (strlit "r") short_division_loop eq_refl _ _ _ Loop Logic.I);exact Rb).
destruct(return_after_store _ _ _ _ _ _ End) as(v & Write & Exit).
destruct(stored_word u v (local_arg "r")(local_arg "k")r kw Ru Ku Write) as(_ & _ & Frame).
apply returned_empty_locals in Exit;subst last;change(memory v addr=memory s addr);rewrite Frame by congruence;exact Mem.
Qed.
Theorem single_digit_workspace_frame {F}(s t:state 64 F) q r m addr ret:
code s=guest_table ->has_word s(strlit "n")(n2w 1) ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "m")m ->
w2n q+8*w2n m<=w2n addr ->r<>addr ->evaluate(function_body guestFn_divmnu,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Nn Q R M Above Sep E;rewrite div_dispatch_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D) as(j & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Slots:has_word h(strlit "n")(n2w 1) /\has_word h(strlit "q")q /\has_word h(strlit "r")r /\has_word h(strlit "m")m)
by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Slots as(Nh & Qh & Rh & Mh).
assert(G:eval h short_test=Some(ValWord(n2w 1))) by(cbn [short_test eval local_arg];rewrite Nh;reflexivity).
rewrite(evaluate_eqn div_dispatch) in Body;cbn [div_dispatch evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body.
destruct(evaluate(short_case,h)) as[[exit|]u] eqn:Branch.
- injection Body as -> ->;exact(short_case_frame h last q r m addr ret C Qh Rh Mh Above Sep Branch).
- exfalso;exact(ends_with_return_sound short_case eq_refl h u Branch).
Qed.
End Qzc97.

Module Qzc98.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Theorem divider_call_above {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=8 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:Qz81.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
End Qzc98.

Module Qzc99.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Lemma returning_clear {F} key n tail (s t:state 64 F) base addr ret:
key<>strlit "i" ->n<dimword 64 ->has_word s key base ->w2n base+8*n<=w2n addr ->
evaluate(Seq(digit_clear key n)tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(digit_clear key n,s)=(None,u) /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\memory u addr=memory s addr.
Proof.
intros Diff Small P Above Run.
destruct(seq_return_after _ _ _ _ _ (fun a z v E=>byte_flow_sound (digit_clear key n) eq_refl a z _ E) Run) as(u & Clear & Tail).
exists u;split;[exact Clear|split;[exact Tail|]];eapply(clear_digits_memory key n s u addr None Diff Small);[|exact Clear].
intros q i Q I;unfold has_word in Q;rewrite P in Q;injection Q as <-;intro Eq;apply(quotient_address_below base i addr ltac:(lia));symmetry;exact Eq.
Qed.
Definition division_tail_layout {F}(s:state 64 F) q r m n:=
has_word s(strlit "q")q /\has_word s(strlit "r")r /\has_word s(strlit "mm")m /\has_word s(strlit "n")n.
Lemma unaffected_division_slots {F} p(s t:state 64 F) q r m n:
(forall key,List.In key [strlit "q";strlit "r";strlit "mm";strlit "n"] ->framed key p=true) ->
evaluate(p,s)=(None,t) ->division_tail_layout s q r m n ->division_tail_layout t q r m n.
Proof. intros Safe E (Q & R & M & Nn);unfold division_tail_layout,has_word;
repeat split;lazymatch goal with |- FLOOKUP _ ?k = _=>rewrite(framed_sound k p (Safe k ltac:(simpl;auto)) s t None E Logic.I);assumption end. Qed.
Theorem workspace_division_tail {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=8 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(divider_call_above b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
End Qzc99.

Module Qzc9a.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Import Qzc99 Qz4d.
Theorem scanned_division_frame {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(workspace_division_tail g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.
End Qzc9a.

Module Qzc9b.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e.
Import Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Import Qzc99 Qz4d.
Import Qz55 Qz56 Qz67 Qzc9a Qzc92 Qzc91 Qzc8f Qzc90.
Lemma packed_denominator_frame {F}(s t:state 64 F) ptr addr:
code s=guest_table ->has_word s(strlit "v")ptr ->divisor_nonzero s(strlit "d") ->w2n ptr+64<=w2n addr ->
evaluate(pack_digits,s)=(None,t) ->
memory t addr=memory s addr /\exists i w,i<8 /\memaddrs t(digit_slot ptr i) /\memory t(digit_slot ptr i)=panSem.Word w /\w<>n2w 0.
Proof.
intros C V (j & limb & J & Read & Nz) Room Pack.
destruct(ordinary_call_exit _ _ _ _ _ Pack Logic.I) as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn [OPT_MMAP eval local_arg] in Args;rewrite V in Args;destruct(FLOOKUP(locals s)(strlit "d")) as[den|] eqn:Ord;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
assert(P:has_word child(strlit "p")ptr) by(unfold child,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- apply(fixed_stores_sound (strlit "p") _ _ digit_offsets child z ptr addr (Some(panSem.Return ret)) P);[|exact Run].
intros off In Eq;assert(off<=56) by(cbn in In;intuition lia);pose proof(w2n_lt addr);apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- apply(nonzero_packed_divisor child z ptr j limb ret J);[|exact Nz|pose proof(w2n_lt addr);lia|exact P|exact Run].
cbn [eval] in Read;rewrite Ord in Read;unfold child,limb_field;cbn [eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
Lemma scanned_length_binding {F}(s t:state 64 F) key ptr len tail p n ret:
code s=guest_table ->has_word s(strlit ptr)p ->eval s len=Some(ValWord n) ->
evaluate(length_bind key ptr len tail,s)=(Some(panSem.Return ret),t) ->
exists w mid last, w2n w<=w2n n /\memory_globals mid=memory_globals s /\
(forall i digit,n=n2w 8 ->i<8 ->memaddrs s(digit_slot p i) ->memory s(digit_slot p i)=panSem.Word digit ->digit<>n2w 0 ->i<w2n w) /\
reached(length_bind key ptr len tail)s tail(set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) /\
evaluate(tail,set_var(strlit key)(ValWord w)(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C P Nn Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & body & ls & rt & val & mid & last & Args & L & Scan & Next & ->).
assert(Entry:Qz81.entry_call s(strlit "digits_len")[local_arg ptr;len] body ls rt).
{ exists vs;split;[exact Args|split;[exact L|]];intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn(length_bind key ptr len tail)) in Bad;
cbn [length_bind evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad. }
cbn [OPT_MMAP] in Args;change(eval s(local_arg ptr)=Some(ValWord p)) in P;rewrite P,Nn in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by(vm_compute;reflexivity).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Slots:has_word en(strlit "p")p /\has_word en(strlit "n")n) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Slots as(Pe & Ne);destruct(digits_length_result en mid n val Ne Scan) as(w & -> & Bound).
exists w,mid,last;split;[exact Bound|split;[exact(read_only_sound no_reads no_reads_sound (function_body guestFn_digits_len) eq_refl en mid _ C Scan)|split]].
- intros i digit Eq I Dom Cell Nz;rewrite Eq in Ne;destruct(nonzero_packed_length en mid p i digit _ C I Pe Ne Dom Cell Nz Scan) as(x & [= <-] & X);lia.
- split;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Scan|reflexivity|change(One=rt);unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence]]|auto].
Qed.
End Qzc9b.

Module Qzc9c.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e.
Import Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Import Qzc99 Qz4d.
Import Qzc9a Qzc92 Qzc91 Qzc8f Qzc90.
Import Qzc9b Qz2ac.
Definition long_divisor_frame {F} root(s:state 64 F) q r addr:=forall en out ret m n,
reached root s (function_body guestFn_divmnu) en ->has_word en(strlit "q")q ->has_word en(strlit "r")r ->
has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n<=w2n m ->w2n m<=8 ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem division_header_frame {F}(s t:state 64 F) q r v u m addr ret:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "v")v ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->
long_divisor_frame order_header s q r addr ->evaluate(order_header,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(returning_sequence pack_digits scan_pair s t ret eq_refl Run) as(a & Pack & Pair).
destruct(packed_denominator_frame s a v addr (proj1 M) V Nz Vroom Pack) as(Mem & i & digit & I & Dom & Cell & Nonzero).
pose proof(discard_call_locals _ _ _ _ Pack) as La;pose proof(mapped_preserved _ _ _ _ Pack M) as Ma.
assert(Va:has_word a(strlit "v")v) by(unfold has_word;rewrite La;exact V).
destruct(scanned_length_binding a t "n" "v" (panLang.Const(n2w 8)) _ v (n2w 8) ret (proj1 Ma) Va eq_refl Pair) as(n & mid & z & Nbound & Mg & Positive & Nsite & Tail & End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero).
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
assert(Mb:mapped b) by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:has_word b(strlit "m")m /\has_word b(strlit "u")u) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm & Bu).
destruct(scanned_length_binding b z "mm" "u" (local_arg "m") scan_suffix u m ret (proj1 Mb) Bu Bm Tail) as(mm & mid2 & last & Mbound & Mg2 & _ & Msite & End2 & Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en) in * end.
assert(MapC:mapped c) by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:division_tail_layout c q r mm n) by(unfold division_tail_layout,c,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached order_header s scan_suffix c) by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(scanned_division_frame c last q r mm n addr ret MapC Lc ltac:(lia) ltac:(lia) Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R) Qe Re Me Ne B ltac:(lia)).
- exact End2.
Qed.
End Qzc9c.

Module Qzc9d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Import Qzbde Qzbdf Qz4b3 Qz40 Qz1c Qz44a Qze3.
Definition divider_counter_state {F}(key:mlstring)(m n:word 64)(lo hi:N)(s:state 64 F):=
code s=guest_table /\has_word s(strlit "m")m /\has_word s(strlit "n")n /\
forall w,has_word s key w ->lo<=w2n w<=hi.
Definition count_guard_window key(g:exp 64):(N*N):=match g with
|Cmp asm.Lower (panLang.Const z)(Var Local k)=>if decide(z=n2w 0 /\k=key)then(1,16)else(0,16)
|Cmp asm.Lower (Var Local k)(Var Local bound)=>if decide(k=key /\(bound=strlit "m" \/bound=strlit "n"))then(0,8)else(0,16)
|_ =>(0,16) end.
Lemma divider_guard_limits {F}(s:state 64 F)key m n lo hi g w:
w2n m<=8 ->w2n n<=8 ->hi<=16 ->divider_counter_state key m n lo hi s ->
eval s g=Some(ValWord w) ->w<>n2w 0 ->
let '(l,h):=count_guard_window key g in divider_counter_state key m n (N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H (C & Mm & Nn & R) G Nz.
assert(Default:divider_counter_state key m n (N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold count_guard_window;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as <-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(has_word s key a) in A;destruct(R _ A)as(L & U);
cbn[eval]in G;rewrite A in G;rewrite Mm in G || rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;
lazymatch type of G with context[(w2n a <? ?v)%N]=>destruct(N.ltb_spec (w2n a) v)end;[lia|injection G as <-;contradiction].
Qed.
End Qzc9d.

Module Qzc9e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Import Qzc9d Qzbde Qzbdf Qz40 Qz1c Qz44a Qz318.
Section Flow.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Definition counter_post p l h:=if framed key p then St l h else St 0 16.
Definition counter_audit p l h:=store_audit p (St l h) (counter_post p l h) (St 0 16).
Lemma widen_counter l h s:h<=16 ->St l h s ->St 0 16 s.
Proof. intros Cap(C & M & Nn & V);split;[exact C|split;[exact M|split;[exact Nn|]]];intros w H;destruct(V _ H);lia. Qed.
Lemma counter_post_wide p l h s:h<=16 ->counter_post p l h s ->St 0 16 s.
Proof. unfold counter_post;destruct(framed key p);intros H S;[apply(widen_counter l h s H S)|exact S]. Qed.
Lemma finish_counter_audit p l h:store_audit p (St l h)(St 0 16)(St 0 16) ->counter_audit p l h.
Proof.
intros(Post & Obs);split;[|exact Obs];intros s t H E;pose proof(Post _ _ H E)as W.
unfold counter_post;destruct(framed key p)eqn:Frame;[|exact W].
destruct W as(C & M & Nn & _);destruct H as(_ & _ & _ & R);split;[exact C|split;[exact M|split;[exact Nn|]]].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ Frame _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_same_on_return p l h:
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->
forall s t,St l h s ->evaluate(p,s)=(None,t) ->St l h t.
Proof.
intros K M Nn s t(C & Mm & N & R)E;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|].
split;[unfold has_word;rewrite(framed_sound _ _ M _ _ _ E Logic.I);exact Mm|].
split;[unfold has_word;rewrite(framed_sound _ _ Nn _ _ _ E Logic.I);exact N|].
intros a A;apply R;unfold has_word in *;rewrite <-(framed_sound _ _ K _ _ _ E Logic.I);exact A.
Qed.
Lemma counter_unchanged p l h:excludes_site word_store_site divider_read_callee p=true ->
framed key p=true ->framed(strlit "m")p=true ->framed(strlit "n")p=true ->counter_audit p l h.
Proof.
intros Ex K M Nn;unfold counter_audit,counter_post;rewrite K;apply audit_no_store;[exact Ex|intros s H;exact(proj1 H)|exact(counter_same_on_return p l h K M Nn)].
Qed.
Lemma counter_store a e l h:h<=16 ->counter_audit(panLang.Store a e)l h.
Proof. intro Cap;apply audit_store;[intros s;apply(widen_counter l h s Cap)|apply counter_same_on_return;reflexivity]. Qed.
Lemma counter_sequence a b l h:h<=16 ->counter_audit a l h ->
counter_audit b (if framed key a then l else 0)(if framed key a then h else 16) ->counter_audit(Seq a b) l h.
Proof.
intros Cap A B;apply finish_counter_audit;eapply audit_seq;[exact A|].
destruct(framed key a)eqn:K;unfold counter_post at 1;rewrite K.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b l h s Cap Q)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|intros s Q;exact(counter_post_wide b 0 16 s (N.le_refl _) Q)].
Qed.
End Flow.
End Qzc9e.

Module Qzc9f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Import Qzc9d Qz4b3 Qzbde Qzbdf Qz40 Qz1c Qz44a.
Definition counter_rhs_ok {F} (key:mlstring)(m n:word 64)l h(e:exp 64):=
forall (s:state 64 F) w,divider_counter_state key m n l h s ->eval s e=Some(ValWord w) ->w2n w<=16.
Lemma counter_constant_zero {F} key m n l h:@counter_rhs_ok F key m n l h (panLang.Const(n2w 0)).
Proof. intros s w _ [= <-];change(0<=16);lia. Qed.
Lemma counter_from_length {F} key m n l h k:
(k=strlit "m" \/k=strlit "n") ->w2n m<=8 ->w2n n<=8 ->@counter_rhs_ok F key m n l h (Var Local k).
Proof. intros[-> | ->] M N s w (_ & Mm & Nn & _) E;cbn[eval]in E;rewrite Mm in E || rewrite Nn in E;injection E as <-;lia. Qed.
Lemma counter_subtract_digit {F} key m n l h k:
((k=key /\0<l /\h<=16) \/(k=strlit "m" /\1<=w2n m<=8) \/(k=strlit "n" /\1<=w2n n<=8)) ->
@counter_rhs_ok F key m n l h (Op asm.Sub [Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w (_ & M & Nn & K) E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> & L & H)|[(-> & L)|(-> & L)]].
- destruct(K a A);lia.
- change(has_word s(strlit "m")a)in A;unfold has_word in M,A;rewrite M in A;injection A as <-;lia.
- change(has_word s(strlit "n")a)in A;unfold has_word in Nn,A;rewrite Nn in A;injection A as <-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma counter_next_digit {F} key m n l h:
h<16 ->@counter_rhs_ok F key m n l h (increment key(n2w 1)).
Proof.
intros H s w (_ & _ & _ & Range) E;cbn[increment eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)key)as[[[a]| |]|]eqn:A;try discriminate E;injection E as <-;destruct(Range a A)as(_ & Cap).
rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.le_trans with(w2n a+1);[apply N.Div0.mod_le|lia].
Qed.
Lemma counter_division_passes {F} key m n l h:
w2n n<=w2n m<=8 ->@counter_rhs_ok F key m n l h Qz4b3.count_expr.
Proof.
intros MN s w (_ & M & Nn & _) E;change(eval s(Op asm.Add [Op asm.Sub [Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
End Qzc9f.

Module Qzca0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Import Qzc9d Qzc9f Qzc9e Qzbde Qzbdf Qz40 Qz1c Qz44a Qz318.
Section Scopes.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_bind_other (s t:state 64 F)name v l h: name<>strlit "m" ->name<>strlit "n" ->name<>key ->
code t=code s ->St l h s ->St l h(set_var name v(set_locals(locals s)t)).
Proof.
intros Nm Nn Nk C (Cs & M & Nw & R).
split;[exact(eq_trans C Cs)|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);congruence || auto.
Qed.
Lemma counter_leave (s t:state 64 F)name l h:name<>strlit "m" ->name<>strlit "n" ->
h<=16 ->St l h s ->St 0 16 t ->St 0 16(leave_local s t name).
Proof.
intros Nm Nn Cap(Cs & M & Nw & R)(Ct & Mt & Nt & Rt);split;[exact Ct|].
split;[exact(leave_word s t name _ _ Nm Mt)|split;[exact(leave_word s t name _ _ Nn Nt)|]].
intros w W;unfold has_word,leave_local in W;cbn[set_locals locals]in W;unfold res_var in W.
destruct(FLOOKUP(locals s)name)eqn:Old;rewrite FLOOKUP_UPDATE in W || rewrite DOMSUB_FLOOKUP_THM in W;
destruct(decide _)as[Eq|Ne];try solve[apply Rt;exact W|discriminate W].
subst name;injection W as W;rewrite W in Old;destruct(R _ Old);lia.
Qed.
Lemma counter_decl_other name sh e b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->
Aud b l h ->Aud(Dec name sh e b)l h.
Proof.
intros Nm Nn Nk Cap Body;apply finish_counter_audit.
eapply audit_declaration;[intros;eapply(counter_bind_other _ _ name);eauto|exact Body|].
intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_bind_read name sh f args b l h:
name<>strlit "m" ->name<>strlit "n" ->name<>key ->h<=16 ->divider_read_callee f=true ->
Aud b l h ->Aud(DecCall name sh f args b)l h.
Proof.
intros Nm Nn Nk Cap Read Body;apply finish_counter_audit.
eapply audit_binding;[exact Read|intros s H;exact(proj1 H)| |exact Body|].
- intros s vs pc ls rt v z H _ E;apply(counter_bind_other s z name v l h Nm Nn Nk);[exact(evaluate_code_invariant _ _ _ _ E)|exact H].
- intros s t H T;apply(counter_leave s t name l h Nm Nn Cap H);exact(counter_post_wide key m n b l h t Cap T).
Qed.
Lemma counter_set_checked s keyval l h:key<>strlit "m" ->key<>strlit "n" ->St l h s ->
(forall w,keyval=ValWord w ->w2n w<=16) ->St 0 16(set_var key keyval s).
Proof.
intros Nm Nn (C & M & Nw & _) Range;split;[exact C|];unfold has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat destruct(decide _);try congruence;split;[exact M|split;[exact Nw|]];intros w Eq;injection Eq as Ev;split;[lia|apply Range;exact Ev].
Qed.
Lemma counter_assign e l h:key<>strlit "m" ->key<>strlit "n" ->counter_rhs_ok (F:=F) key m n l h e ->
Aud(Assign Local key e)l h.
Proof.
intros Nm Nn R;apply finish_counter_audit;apply audit_no_store;[reflexivity|intros s H;exact(proj1 H)|].
intros s t H E;destruct(assignment_state _ _ _ _ E)as(v & A & ->).
apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
Qed.
Lemma counter_decl_self sh e b l h:key<>strlit "m" ->key<>strlit "n" ->h<=16 ->counter_rhs_ok (F:=F) key m n l h e ->
Aud b 0 16 ->Aud(Dec key sh e b)l h.
Proof.
intros Nm Nn Cap R Body;apply finish_counter_audit;eapply audit_declaration;[|exact Body|].
- intros s v H A;apply(counter_set_checked s v l h Nm Nn H);intros w ->;exact(R s w H A).
- intros s t H T;apply(counter_leave s t key l h Nm Nn Cap H);exact(counter_post_wide key m n b 0 16 t (N.le_refl _) T).
Qed.
End Scopes.
End Qzca0.

Module Qzca1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem panProps.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Import Qzc9d Qzc9e Qzbde Qzbdf Qz5f3.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(divider_counter_state (F:=F) key m n).
Local Abbreviation Aud:=(counter_audit (F:=F) key m n).
Lemma counter_if g a b l h:h<=16 ->Aud a l h ->Aud b l h ->Aud(If g a b)l h.
Proof.
intros Cap A B;apply finish_counter_audit;apply audit_if.
- refine(audit_strengthen a _ _ _ _ _ _ _ A);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n a l h s Cap P)].
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros s H;exact(proj1 H)|intros s P;exact(counter_post_wide key m n b l h s Cap P)].
Qed.
Lemma counter_while g b l h:w2n m<=8 ->w2n n<=8 ->h<=16 ->ordinary_with_bytes b=true ->
Aud b (fst(count_guard_window key g))(snd(count_guard_window key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply finish_counter_audit;refine(audit_strengthen (While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16) _ _ _);[intros s P;exact(widen_counter key m n l h s Cap P)|intros;assumption|].
eapply audit_while with(T:=St(fst(count_guard_window key g))(snd(count_guard_window key g)));[|exact O|].
- intros s w H G Nz;pose proof(divider_guard_limits s key m n 0 16 g w M N (N.le_refl _) H G Nz)as On.
destruct(count_guard_window key g)as[lo hi];cbn[fst snd]in *;destruct On as(C & Mm & Nn & Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(audit_strengthen b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(counter_post_wide key m n b (fst(count_guard_window key g))(snd(count_guard_window key g)) s);[|exact Q].
unfold count_guard_window;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;
destruct g2;try reflexivity;repeat match goal with |-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
End Qzca1.

Module Qzca2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import Qz28 Qz2 Qz1 Qz5 Qz44 Qz43 Qzb9 Qz80 Qzb Qz7f Qzc Qz3 Qz18 Qz20 Qz12 Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzba Qzbb Qz42 Qz29 Qz64.
Import Qzbc Qz30a Qz2ac Qzcb Qz107 Qz61 Qzb5.
Import Qz4b2 Qz2ab Qz2bb.
Local Opaque evaluate.
Import Qzc9d Qzc9f Qzc9e Qzca0 Qzca1 Qzbde.
Ltac closed_nat_range:=first[lia|solve[vm_compute;discriminate || reflexivity]].
Ltac divider_assignment:=
first[apply counter_constant_zero
|apply counter_from_length;[left;reflexivity|lia|lia]
|apply counter_from_length;[right;reflexivity|lia|lia]
|apply counter_subtract_digit;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]]
|apply counter_next_digit;closed_nat_range
|apply counter_division_passes;lia].
Ltac divider_audit_step:=
first[solve[apply counter_unchanged;vm_compute;reflexivity]
|apply counter_store;closed_nat_range
|apply counter_assign;[discriminate|discriminate|divider_assignment]
|apply counter_sequence;[closed_nat_range| |]
|apply counter_if;[closed_nat_range| |]
|apply counter_while;[lia|lia|closed_nat_range|vm_compute;reflexivity|]
|apply counter_decl_self;[discriminate|discriminate|closed_nat_range|divider_assignment|]
|apply counter_decl_other;[discriminate|discriminate|discriminate|closed_nat_range|]
|apply counter_bind_read;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem divider_index_audited {F} m n:2<=w2n n<=w2n m ->w2n m<=8 ->
counter_audit (F:=F)(strlit "i")m n (function_body guestFn_divmnu) 0 16 /\
counter_audit (F:=F)(strlit "j")m n (function_body guestFn_divmnu) 0 16.
Proof.
intros Low Cap;split;cbn[function_body guestFn_divmnu body];repeat divider_audit_step.
Qed.
End Qzca2.

Module Qzca3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e.
Import Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Import Qzc99 Qz4d.
Import Qzc9a Qzc92 Qzc91 Qzc8f Qzc90.
Import Qzc9b.
Import Qzc9c.
Import lemmas.
Import Qzbdf Qz17c Qz624 Qz318 Qz4f9.
Definition workspace_offset_read(e:exp 64):option N:=match e with
|Op asm.Add [Var Global g;panLang.Const w]=>if decide(g=workspace_key)then Some(w2n w)else None|_=>None end.
Lemma workspace_offset_bound {F}(s:state 64 F)ws e off w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->workspace_offset_read e=Some off ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+off.
Proof.
intros G K E;unfold workspace_offset_read in K;destruct e;try discriminate K;destruct b;try discriminate K;
destruct l as[|a [|c [|other rest]]];try discriminate K;destruct a;try discriminate K;destruct v;try discriminate K;
destruct c;try discriminate K;destruct(decide _)as[->|];[injection K as <-|discriminate K].
cbn[eval extra.OPT_MMAP]in E;rewrite G in E;injection E as <-;rewrite(proj1 WORD_ADD_0);unfold word_add;rewrite w2n_n2w;apply N.Div0.mod_le.
Qed.
Definition acceptable_pointer_binding (key:mlstring) cap (name:mlstring) e:=if decide(key=name)then
match workspace_offset_read e with Some off=>off<=?cap|None=>false end else true.
Lemma bound_pointer_decl {F}(s:state 64 F)ws key cap e w:
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->acceptable_pointer_binding key cap key e=true ->
eval s e=Some(ValWord w) ->w2n w<=w2n ws+cap.
Proof. intros G K E;unfold acceptable_pointer_binding in K;destruct(decide(key=key));[|contradiction].
destruct(workspace_offset_read e)as[off|]eqn:Off;[apply N.leb_le in K|discriminate K].
pose proof(workspace_offset_bound s ws e off w G Off E);lia. Qed.
Fixpoint pointer_stays_bounded key cap(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>pointer_stays_bounded key cap a &&pointer_stays_bounded key cap b
|While _ b=>pointer_stays_bounded key cap b
|Dec name _ e b=>acceptable_pointer_binding key cap name e &&pointer_stays_bounded key cap b
|DecCall name _ f _ b=>negb(bool_decide(key=name)) &&divider_read_callee f &&pointer_stays_bounded key cap b
|panLang.Call (Some(None,None)) f _=>divider_read_callee f
|panLang.Call _ _ _=>false
|_=>framed key p end.
Lemma pointer_stays_framed key cap p:pointer_stays_bounded key cap p=true ->framed key p=true.
Proof.
induction p;cbn[pointer_stays_bounded framed];intros H;try assumption;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end;try solve[auto|apply andb_true_iff;auto].
destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate;reflexivity.
Qed.
Definition slot_below {F}(s:state 64 F)key cap:=forall w,has_word s key w ->w2n w<=cap.
Lemma pointer_slot_run {F} p (s t:state 64 F)r key cap bound:
pointer_stays_bounded key cap p=true ->evaluate(p,s)=(r,t) ->resumes r ->slot_below s key bound ->slot_below t key bound.
Proof. intros P E Good B w H;apply B;unfold has_word in *;rewrite <-(framed_sound key p (pointer_stays_framed key cap p P) s t r E Good);exact H. Qed.
Lemma bounded_pointer_stores {F}(start:state 64 F)root ws key cap:
code start=guest_table ->FLOOKUP(globals start)workspace_key=Some(ValWord ws) ->keeps_key workspace_key post_workspace_function root=true ->
pointer_stays_bounded key cap root=true ->slot_below start key(w2n ws+cap) ->
forall a e u,reached root start (panLang.Store a e)u ->slot_below u key(w2n ws+cap).
Proof.
intros C W Stable OK Init.
assert(All:forall p s,reached root start p s ->(pointer_stays_bounded key cap p=true /\slot_below s key(w2n ws+cap)) \/excludes_site word_store_site divider_read_callee p=true).
{ intros p s R;induction R as[|p s q u At IH Edge];[left;auto|].
pose proof(path_code _ _ C _ _ At)as Cs.
destruct IH as[(P & B)|Ex];[|right;exact(exclusion_step _ _ divider_reads_closed _ _ _ _ Cs Edge Ex)].
assert(G:FLOOKUP(globals s)workspace_key=Some(ValWord ws))by(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C Stable At));exact W).
destruct Edge;cbn[pointer_stays_bounded]in P;
repeat match goal with H:(_&&_)%bool=true|-_=>apply andb_true_iff in H as[? ?]end.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L.
destruct(decide _)as[Eq|Ne];[subst x|apply B;exact L].
injection L as L;subst val;eapply(bound_pointer_decl s ws key cap e w);eassumption.
- left;auto.
- left;split;[assumption|eapply pointer_slot_run;[|eassumption|exact Logic.I|exact B];eassumption].
- left;destruct(negb _);auto.
- right;assert(Allow:divider_read_callee f=true)by(destruct kind as[[dst handler]|];[destruct dst,handler|];try discriminate P;exact P).
match goal with A:Qz81.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A Allow)end.
- right;match goal with A:Qz81.entry_call _ _ _ _ _ _|-_=>exact(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ Cs A ltac:(assumption))end.
- left;auto.
- left;split;[exact P|eapply pointer_slot_run;[exact P|eassumption| |exact B]].
match goal with H:_=None \/_=Some panSem.Continue|-_=>destruct H as[->| ->];exact Logic.I end.
- destruct dst;discriminate P.
- left;split;[assumption|intros w L];unfold has_word in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;destruct(decide _)as[Eq|Ne];[subst;exfalso;match goal with X:negb(bool_decide _)=true|-_=>rewrite bool_decide_eq_true_2 in X by reflexivity;discriminate X end|apply B;exact L]. }
intros a e u R;destruct(All _ _ R)as[(_ & B)|Ex];[exact B|discriminate Ex].
Qed.
End Qzca3.

Module Qzca4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qz31f Qz318.
Definition divider_entry_mark(p:prog 64):=match p with
|Dec i One _ (Dec j One _ (Seq (If(Cmp asm.Equal(Var Local n)(panLang.Const w)) (Dec d One (panLang.Load One (Var Local v)) (Dec k One _ _)) _) (Dec un One _ (Dec vn One _ _))))=>
bool_decide(i=strlit "i" /\j=strlit "j" /\n=strlit "n" /\d=strlit "d" /\v=strlit "v" /\k=strlit "k" /\un=strlit "un" /\vn=strlit "vn" /\w=n2w 1)|_=>false end.
Definition divider_entry_name f:=bool_decide(f=strlit "divmnu").
Example divider_entry_shape:divider_entry_mark(function_body guestFn_divmnu)=true /\
forallb(declaration_origin divider_entry_mark divider_entry_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent divider_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. split;[reflexivity|split].
- vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Theorem divider_empty_temporaries {F}(s en:state 64 F):code s=guest_table ->
reached scan_body s (function_body guestFn_divmnu)en ->
forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->FLOOKUP(locals en)key=None.
Proof.
intros C R key Member;destruct divider_entry_shape as(Mark & Decls & Parents).
destruct(reached_incoming divider_entry_mark(fun _=>false)divider_entry_name Decls Parents scan_body s en (function_body guestFn_divmnu) C eq_refl eq_refl R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Filt & _ & (vs & A & Look & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Filt;subst f.
assert(Fn:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as LS SH;subst|discriminate Look].
destruct vs as[|a [|b [|c [|d [|e [|f rest]]]]]];
destruct Member as[<-|[<-|[<-|[<-|[]]]]];reflexivity.
Qed.
End Qzca4.

Module Qzca5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e.
Import Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Import Qzc99 Qz4d.
Import Qzc9a Qzc92 Qzc91 Qzc8f Qzc90.
Import Qzc9b.
Import Qzc9c.
Import Qzc9d Qzc9e Qzca2 Qzca3 Qzca4 Qz624 Qz17c Qz61e Qz61f.
Import lemmas.
Theorem long_divider_workspace {F}(s:state 64 F)ws addr:
mapped s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
long_divisor_frame Qz2ab.scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length Cap Run.
set(div:=function_body guestFn_divmnu)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Stable:keeps_key workspace_key post_workspace_function div=true)by reflexivity.
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked Qz2ab.scan_body s div en (proj1 M) eq_refl At));exact W. }
pose proof(divider_empty_temporaries s en (proj1 M) At)as Fresh.
assert(Free:forall key,List.In key(map strlit ["i";"j";"un";"vn"]) ->forall cap,slot_below en key cap).
{ intros key In bound w H;unfold has_word in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->
forall a e u,reached div en (panLang.Store a e)u ->slot_below u key(w2n ws+off)).
{ intros key off Choices;apply(bounded_pointer_stores en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+ intros w H;unfold has_word in Q,H;rewrite Q in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ intros w H;unfold has_word in R,H;rewrite R in H;injection H as <-;rewrite frame_slot_offset by(pose proof(w2n_lt addr);lia);lia.
+ apply Free;simpl;auto.
+ apply Free;simpl;auto. }
destruct(divider_index_audited (F:=F) m n Length Cap)as(I & J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en (panLang.Store a e)u ->divider_counter_state k m n 0 16 u).
{ intros k K;assert(S:divider_counter_state k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto) 16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(typed_division_frame en out (w2n ws) addr (Some(panSem.Return ret)) C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _ (or_introl eq_refl) _ _ _ Site)as(_ & Mu & Nu & Ui).
unfold division_limits,division_variables in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as <-;exact(Ptrs _ _ (or_introl(conj eq_refl eq_refl)) _ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_introl(conj eq_refl eq_refl))) _ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as <-;exact(Ptrs _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl)))) _ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as <-;unfold has_word in H,Nu;rewrite Nu in H;injection H as <-;cbn[relative_bound fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as <-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as <-;exact(proj2(proj2(proj2(proj2(Idx _ (or_intror eq_refl) _ _ _ Site))) _ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as <-;unfold has_word in H,Mu;rewrite Mu in H;injection H as <-;cbn[relative_bound fst snd];lia|discriminate Bound].
Qed.
End Qzca5.

Module Qzca6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e.
Import Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qzc97 Qzc96 Qz4a Qz82 Qz4b4.
Import Qz42 Qzc98 Qz171 Qz170 Qz5f3.
Import Qzc99 Qz4d.
Import Qzc9a Qzc92 Qzc91 Qzc8f Qzc90.
Import Qzc9b.
Import Qzc9c.
Theorem digit_wrapper_region {F}(s t:state 64 F) ws u m addr ret:
mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "u")u ->
has_word s(strlit "m")m ->divisor_nonzero s(strlit "d") ->w2n m<=8 ->w2n ws+640<=w2n addr ->
long_divisor_frame scan_body s (ws+n2w 216)%w (ws+n2w 352)%w addr ->
evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm (j & limb & J & Read & Nz) Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(q & z & Q & T1 & ->).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 W) in Q;injection Q as <-.
destruct(returned_decl _ _ _ _ _ _ _ T1) as(r & z2 & Rr & T2 & ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 W) in Rr end;injection Rr as <-.
destruct(returned_decl _ _ _ _ _ _ _ T2) as(v & z3 & Pv & T3 & ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 W) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Reach:reached scan_body s order_header h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(workspace_address_eval s ws 216 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 352 W)|reflexivity]]|apply dec_run;[exact(workspace_address_eval _ ws 560 W)|reflexivity]]. }
assert(Slots:has_word h(strlit "q")(ws+n2w 216)%w /\has_word h(strlit "r")(ws+n2w 352)%w /\has_word h(strlit "v")(ws+n2w 560)%w /\has_word h(strlit "u")u /\has_word h(strlit "m")m /\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d")) by(unfold h,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh & Rh & Vh & Uh & Mh & D).
assert(Nh:divisor_nonzero h(strlit "d")) by(exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr) as Fit.
eapply(division_header_frame h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite frame_slot_offset by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n (reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
End Qzca6.

Module Qzca7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.

Import Qz624 Qzc94 Qz4b4.
Definition digit_dest (numerator:bool):=strlit(if numerator then "u" else "v").
Definition digit_input (numerator:bool):=strlit(if numerator then "a" else "d").
Definition digit_buffer_offset (numerator:bool):N:=if numerator then 424 else 560.
Definition pack_call(numerator:bool):prog 64:=panLang.Call(Some(None,None))(strlit "u256_to_digits")[Var Local(digit_dest numerator);Var Local(digit_input numerator)].
Definition pack_call_mark num(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;Var Local x]=>bool_decide(f=strlit "u256_to_digits" /\k=digit_dest num /\x=digit_input num)
|_=>false end.
Definition pack_cont (num:bool):=if num then packed_call_site else scan_pair.
Definition pack_parent num:=Dec(digit_dest num)One(workspace_address(digit_buffer_offset num))(Seq(pack_call num)(pack_cont num)).
Example pack_buffer_route num:unique_route [declaration_tail;seq_first](pack_call_mark num)(pack_parent num)(pack_call num).
Proof. destruct num;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_pack_buffer {F}num(start s:state 64 F)ws:
code start=guest_table ->reached Qz1e.entry_call start(pack_call num)s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
has_word s(digit_dest num)(ws+n2w(digit_buffer_offset num))%w.
Proof.
intros C Site W;destruct(recover_route _ _ _ _ _ _ (pack_buffer_route num) C Site)
as(p & At & b & t & [= <-] & Edge & q & u & [= <-] & Step & _ & ->).
inversion Edge;subst;inversion Step;subst.
match goal with A:eval ?st ?e=Some ?v|-_=>change(eval st(workspace_address(digit_buffer_offset num))=Some v)in A;assert(G:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by exact W;rewrite(workspace_address_eval st ws _ G)in A;injection A as <- end.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
all:destruct num;discriminate.
Qed.
End Qzca7.

Module Qzca8.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz170 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qzef Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qz31f Qz318.
Import Qzca7 Qz1c6 Qz32a Qz31e.
Definition validation_callees f:=existsb(fun x=>bool_decide(f=strlit x))
["alloc";"bit_length64";"calculate_base_fee_per_gas";"calculate_blob_gas_price";"calculate_excess_blob_gas";"check_gas_limit";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"encode_header";"header_hash";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"memcpy";"memeq";"memzero";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"taylor_exponential";"trap_with";"u256_add";"u256_bit_length";"u256_byte_length";"u256_div";"u256_divmod";"u256_eq";"u256_from_word";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_be_min";"u256_to_digits";"udiv";"udivmod";"validate_header"].
Definition digit_pack_mark p:=pack_call_mark true p ||pack_call_mark false p.
Definition forbidden_digit_parent(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>
if decide(f=strlit "digits_divmod")then negb(packed_call_marker p)else
if decide(f=strlit "u256_to_digits")then negb(digit_pack_mark p)else false
|_=>false end.
Example validation_digit_sites:
forallb(excluded_entry forbidden_digit_parent validation_callees)(functions guestAst)=true /\
excludes_site forbidden_digit_parent validation_callees header_body=true /\
guest_sites digit_pack_mark Qz1e.entry_call=[pack_call false;pack_call true] /\
guest_sites packed_call_marker Qz1e.entry_call=[packed_call_site].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pack_body_mark(p:prog 64):=match p with
|Seq(panLang.Store(Var Local k)(Op asm.And[RField 0 (Var Local a);panLang.Const w]))_=>
bool_decide(k=strlit "p" /\a=strlit "a" /\w=n2w 4294967295)|_=>false end.
Definition wrapper_body_mark(p:prog 64):=match p with
|Dec q One (Op asm.Add [Var Global g;panLang.Const w]) (Dec r One _ (Dec v One _ _))=>
bool_decide(q=strlit "q" /\g=strlit "u256_ws" /\w=n2w 216 /\r=strlit "r" /\v=strlit "v")|_=>false end.
Definition digits_callee(pack:bool):=strlit(if pack then "u256_to_digits" else "digits_divmod").
Definition digits_body(pack:bool):=if pack then function_body guestFn_u256_to_digits else Qz2ab.scan_body.
Definition digits_body_mark(pack:bool):=if pack then pack_body_mark else wrapper_body_mark.
Example digits_body_origin pack:let mark:=digits_body_mark pack in mark(digits_body pack)=true /\mark header_body=false /\
forallb(declaration_origin mark(fun f=>bool_decide(f=digits_callee pack)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent mark(fun _=>false))(fun _=>true)header_body=true.
Proof. destruct pack;vm_compute;repeat split;reflexivity. Qed.
Theorem validator_digit_caller {F}pack(start en s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start header_body en ->reached header_body en (digits_body pack)s ->
exists p u args ls rt,reached Qz1e.entry_call start p u /\reached header_body en p u /\
(if pack then p=pack_call false \/p=pack_call true else p=packed_call_site) /\
calls_here p (digits_callee pack)args /\Qz81.entry_call u(digits_callee pack)args(digits_body pack)ls rt /\
s=set_locals ls(dec_clock u).
Proof.
intros C Root R;destruct(digits_body_origin pack)as(Mark & Off & Decls & Parents & No);pose proof(path_code _ _ C _ _ Root)as Ce.
destruct(reached_incoming (digits_body_mark pack)(fun _=>false)(fun f=>bool_decide(f=digits_callee pack)) Decls Parents _ en s _ Ce No Off R Mark)
as(p & u & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct validation_digit_sites as(Closed & Safe & Packs & Wrappers).
pose proof(excluded_reach _ _ Closed header_body en p u Ce Safe At)as Good.
exists p,u,args,ls,rt;split;[exact Full|split;[exact At|split;[|auto]]].
destruct pack.
- assert(Mp:digit_pack_mark p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(digit_pack_mark site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected digit_pack_mark _ _ _ _ C Full Mp)as In;rewrite Packs in In;destruct In as[<-|[<-|[]]];auto.
- assert(Mp:packed_call_marker p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];lazymatch type of Good with forbidden_digit_parent ?site=false=>change(negb(packed_call_marker site)=false)in Good end;apply negb_false_iff in Good;exact Good).
pose proof(reached_selected packed_call_marker _ _ _ _ C Full Mp)as In;rewrite Wrappers in In;destruct In as[<-|[]];reflexivity.
Qed.
End Qzca8.

Module Qzca9.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qz2ac Qzef Qz4a Qzca5 Qzca6 Qz624 Qzca7 Qz170 Qz42.
Lemma pack_frame_at_caller {F}num(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached Qz1e.entry_call start(pack_call num)call ->
Qz81.entry_call call(strlit "u256_to_digits")[Var Local(digit_dest num);Var Local(digit_input num)](function_body guestFn_u256_to_digits)ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(function_body guestFn_u256_to_digits,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & L & _) W Fit Run;pose proof(reached_pack_buffer num start call ws (proj1 M) Site W)as Ptr.
cbn[OPT_MMAP eval]in Args;rewrite Ptr in Args;destruct(FLOOKUP(locals call)(digit_input num))as[v|]eqn:V;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite(path_code _ _ (proj1 M) _ _ Site)in L;destruct(point_dispatch _ _ _ _ Fn _ _ _ _ L)as(_ & ->).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(P:has_word entry(strlit "p")(ws+n2w(digit_buffer_offset num))%w)by reflexivity.
apply(fixed_stores_sound _ _ _ digit_offsets entry mid _ addr (Some(panSem.Return ret)) P);[|exact Run].
intros off Member Eq;assert(S:off<=56)by(simpl in Member;intuition lia).
assert(O:digit_buffer_offset num<=560)by(destruct num;cbn[digit_buffer_offset];lia).
pose proof(w2n_lt addr)as Hi;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(rewrite ?frame_slot_offset by lia;lia);lia.
Qed.
Lemma packed_wrapper_at_caller {F}(start call mid:state 64 F)ls rt ws addr ret:
mapped start ->reached Qz1e.entry_call start packed_call_site call ->
Qz81.entry_call call(strlit "digits_divmod")[local_arg "u";panLang.Const(n2w 8);local_arg "b"] Qz2ab.scan_body ls rt ->
FLOOKUP(globals call)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n addr ->
evaluate(Qz2ab.scan_body,set_locals ls(dec_clock call))=(Some(panSem.Return ret),mid) ->
memory mid addr=memory call addr.
Proof.
intros M Site (vs & Args & Lookup & _) Ws Room Run;pose proof(path_mapped _ _ _ _ M Site)as Mc.
pose proof(reached_denominator_nonzero start call (proj1 M) Site)as(j & limb & J & Read & Nz).
cbn[OPT_MMAP local_arg eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)(strlit "b"))as[b|]eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2ab.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Fn in Lookup;destruct(_ && _)%bool eqn:Sh;[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(shaped_one inp (eq_sym Shape))as[u ->].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:divisor_nonzero en(strlit "d")).
{ exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
unfold en;cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read. }
exact(digit_wrapper_region en mid ws u (n2w 8) addr ret Mc Ws eq_refl eq_refl D (N.le_refl _) Room (long_divider_workspace en ws addr Mc Ws Room)Run).
Qed.
End Qzca9.

Module Qzcaa.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz17c Qz41a Qz44d Qz44b Qz76 Qz63 Qz4f Qz18 Qz3 Qze0 Qz1c6 Qz173 Qz7 Qz8f.
Import Qz1 Qz44e Qz67 Qz38c Qz389 Qz41b Qz378 Qz9d Qz414.
Local Opaque evaluate guest_table.

Import Qz171 Qz8c Qz50 Qz320 Qz389 Qz1c7 Qz38f Qz2aa Qz44 Qz43 Qz40.
Import Qze3 Qzc8a Qz2ab Qz4b4 Qzc8d.
Import Qzc8e Qzc8f Qzc91.
Import Qzc92 Qze6 Qz3b8 Qz4f9 Qz32b.
Import Qzc93 Qz1e Qz5.
Import Qzc94.
Import Qz2ac Qzef Qz4a Qzca5 Qzca6 Qz624 Qzca7 Qz170 Qz42.
Import Qzca8 Qzca9 Qzc7c Qzc87 Qz31e.
Lemma validator_division_frame {F}(start en:state 64 F)ws:
mapped start ->reached Qz1e.entry_call start header_body en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->header_digit_words en ws.
Proof.
intros M Root Ws f vs pc ls sh Writer Lookup u v rv Reach Run a Above.
assert(Keep:forall p call,reached header_body en p call ->FLOOKUP(globals call)workspace_key=Some(ValWord ws)).
{ intros p call At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked header_body en p call (path_code _ _ (proj1 M) _ _ Root) eq_refl At));exact Ws. }
apply orb_true_iff in Writer as[W|W];apply bool_decide_spec in W;subst f.
- assert(Fn:FLOOKUP guest_table(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc;destruct(validator_digit_caller true start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
assert(S:exists num,p=pack_call num)by(destruct Sites as[->| ->];[exists false|exists true];reflexivity).
destruct S as[num ->];destruct Here as[_ <-];exact(pack_frame_at_caller num start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
- assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(Qz2ab.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(lookup_body _ _ _ _ _ _ _ _ Fn Lookup)as Eq;subst pc.
destruct(validator_digit_caller false start en u (proj1 M) Root Reach)as(p & call & args & ps & rt & Full & At & Sites & Here & E & ->).
subst p;destruct Here as[_ <-];exact(packed_wrapper_at_caller start call v ps rt ws a rv M Full E (Keep _ _ At) Above Run).
Qed.
End Qzcaa.

Module Qzcab.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6 Qzc49.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzc89 Qzcaa.
Theorem initialized_validated_block_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out hdr,reached Qz1e.entry_call start environment_setup out /\reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
allocated_through(w2n hdr)(globals out) /\sponge_block_table out hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & out & hdr & ws & Root & W & Visit & Next & Finish).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exists out,hdr;split;[exact Visit|split;[exact Next|exact(Finish(validator_division_frame start en ws M Root W))]].
Qed.
End Qzcab.

Module Qzcac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qz63 Qzc77 Qzc63 Qzc60 Qz4fa Qzfc Qz2e9 Qzc49 Qzc76 Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Theorem environment_crosses_execute:system_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply system_route_stop|apply system_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.
Definition environment_marker(p:prog 64):=match p with Seq panLang.Skip(Seq(panLang.Call(Some(Some(Global,k),None))f [panLang.Const w])_)=>bool_decide(k=strlit "be" /\f=strlit "alloc" /\w=n2w 120)|_=>false end.
Theorem environment_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start environment_setup s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena environment_marker start s environment_setup lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
End Qzcac.

Module Qzcad.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qz334 Qz87 Qz335.
Theorem initialized_execute_suffix_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists t hdr,reached Qz1e.entry_call start execute_suffix t /\reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals t) /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_validated_block_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Site & Next & (floor & Ptr & Low & High) & Table).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & _);destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
exists t,hdr;split;[eapply reached_trans;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))]. }
apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _)).
- rewrite <-(f_equal snd Mg:globals last=globals t);exact(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms) eq_refl _ _ Run).
- rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms).
- intros a _ Bound;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.
End Qzcad.

Module Qzcae.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37a Qz74 Qz1fe Qzc3.

Import Qz384 Qz67 Qz4f Qz154 Qz159 Qz5b8 Qz150.
Import Qz6a1 Qz62f Qz378 Qz62a Qz62c Qz3ab Qz334 Qz87 Qz335 Qz5ba.
Inductive block_factory:=BlockAllocate|BlockList|BlockHashTable.
Definition block_factory_name k:=strlit(match k with BlockAllocate=>"alloc"|BlockList=>"lst_new"|BlockHashTable=>"htab_new" end).
Definition block_factory_floor:=add_arena_routine table_floor_env(strlit "lst_new").
Lemma block_factory_floor_sound {F} low:@credit_env(allocated_through low) F block_factory_floor.
Proof. exact(@extend_credit_env _ (unrelated_heap_floor low) F table_floor_env (strlit "lst_new") (table_floor_env_sound low)). Qed.
Lemma block_factory_frame {F}k(s t:state 64 F)args pc ls sh ret low frame:
mapped s ->Qz81.entry_call s(block_factory_name k)args pc ls sh ->allocated_through low(globals s) ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->allocated_through low(globals t) /\holds frame(memory t).
Proof.
intros M Call Floor Cells Held Run;pose proof Call as(vs & Args & L & Tick);rewrite(proj1 M)in L.
split.
- apply(block_factory_floor_sound low (block_factory_name k) ltac:(destruct k;vm_compute;reflexivity) vs pc ls sh L (dec_clock s) t ret M Floor Run).
- destruct Floor as(hp & Heap & Lo & Hi);assert(Below:owned_below frame hp)by(intros a A;specialize(Cells a A);lia).
destruct k.
+ rewrite(allocating_call_memory _ _ _ _ (dec_clock s) t ret L (proj1 M) Run);exact Held.
+ destruct(fresh_constructor_entry ListHeader s args pc ls sh (proj1 M) Call)as(-> & cap & Cap).
exact(fresh_list_frames_heap (set_locals ls(dec_clock s)) t hp cap ret frame (proj1 M) Heap Hi Cap Run Below Held).
+ destruct(fresh_constructor_entry HashTableHeader s args pc ls sh (proj1 M) Call)as(-> & key & cap & Key & Cap).
exact(fresh_table_frames_heap (set_locals ls(dec_clock s)) t hp key cap ret frame (proj1 M) Heap Hi Key Cap Run Below Held).
Qed.
End Qzcae.

Module Qzcaf.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qze6 Qz36e Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37a Qz74 Qz1fe Qzc3.

Import Qz384 Qz67 Qz4f Qz154 Qz159 Qz5b8 Qz150.
Import Qzcae Qz8f3 Qz378 Qz3ab ProtectedGlobal Qz2b5.
Definition prior_words (low:N) (m:word_heap):heap_assertion.
Proof. refine {|cells:=fun a=>w2n a+8<=low; holds:=fun h=>forall a,w2n a+8<=low ->h a=m a|}.
intros x y Same H a Low;rewrite Same by exact Low;apply H,Low. Defined.
Definition block_output_layout {F}(s:state 64 F)(hdr bo:word 64):=FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals s) /\sponge_block_table s hdr.
Lemma block_factory_globals {F}k(s t:state 64 F)args pc ls sh ret:
code s=guest_table ->Qz81.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall key,key=strlit "bo" \/ key=strlit "bs" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C (vs & _ & L & _) Run key K;rewrite C in L.
refine(preserves_key_sound key 4 (block_factory_name k) _ vs pc ls sh L (set_locals ls(dec_clock s)) t _ C Run).
destruct K as[->| ->];destruct k;vm_compute;reflexivity. Qed.
Lemma factory_output_layout {F} k(s t:state 64 F)args pc ls sh ret hdr bo:
mapped s ->block_output_layout s hdr bo ->Qz81.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Call Run.
destruct(block_factory_frame k s t args pc ls sh ret (w2n bo+88) (prior_words (w2n bo+88)(memory s)) M Call Floor ltac:(auto) ltac:(intros a A;reflexivity) Run)as(Ft & Mem).
pose proof(block_factory_globals k s t args pc ls sh ret (proj1 M) Call Run)as Globals.
split;[rewrite Globals by auto;exact Bo|split;[exact Low|split;[exact Ft|]]].
apply(sponge_block_table_frame s t hdr hdr Tab (N.le_refl _));[apply Globals;auto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Mem;lia].
Qed.
Lemma output_store_layout {F}(s t:state 64 F)hdr bo off value:
mapped s ->block_output_layout s hdr bo ->off<88 ->evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (Bo & Low & Floor & Tab) Off Run;destruct Floor as(hp & H & End & Cap).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[rewrite G;exact Bo|split;[exact Low|split;[unfold allocated_through;rewrite G;exists hp;exact(conj H(conj End Cap))|]]].
apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros a _ Bound;apply(store_above s t (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|exact Run|lia].
Qed.
End Qzcaf.

Module Qzcb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qz1c3 Qzc77.
Definition bal_initialization_site:=checked_suffix "bal_init" output_tail.
Definition output_table_route(p:prog 64):=forall F(s sys:state 64 F)hdr bo,mapped s ->block_output_layout s hdr bo ->reached p s sysbody sys ->
exists t,reached p s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\block_output_layout t hdr bo.
Lemma output_route_stop:output_table_route bal_initialization_site.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|auto]. Qed.
Lemma output_route_store off value q:off<88 ->output_table_route q ->output_table_route(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) (Store(gas_addr(strlit "bo")off)value) _ _ _ (proj1 M) eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>destruct(Next F _ sys hdr bo (mapped_preserved _ _ _ _ E M)(output_store_layout _ _ _ _ _ _ M Layout Small E) Tail)as(t & At & Rest)end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Lemma output_route_factory k key sh args q:outside_system(block_factory_name k)=true ->output_table_route q ->
output_table_route(DecCall key sh (block_factory_name k)args q).
Proof.
intros Allowed Next F s sys hdr bo M Layout R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ (proj1 header_excludes_system) _ _ _ _ _ _ (proj1 M) E Allowed)as No end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) _ _ _ _ (child_code _ _ _ _ (proj1 M) Edge) No Tail);discriminate.
- lazymatch goal with C:Qz81.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(factory_output_layout k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(mapped_preserved _ _ _ _ E M)as Map; lazymatch type of Tail with reached _ ?entry _ _=>destruct(Next F entry sys hdr bo Map Kept Tail)as(t & At & Rest) end end.
exists t;split;[eapply reached_trans;[eapply reached_child;[constructor|exact Edge]|exact At]|exact Rest].
Qed.
Theorem output_crosses_factories:output_table_route output_tail.
Proof. repeat first[apply output_route_stop|apply output_route_store;[vm_compute;reflexivity|]|apply(output_route_factory BlockAllocate);[reflexivity|]|apply(output_route_factory BlockList);[reflexivity|]]. Qed.
End Qzcb0.

Module Qzcb1.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Theorem initialized_execute_body_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists en hdr,reached Qz1e.entry_call start block_body en /\reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\allocated_through(w2n hdr)(globals en) /\sponge_block_table en hdr.
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & Visit & Next & T).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hdr;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|exact(conj Rest T)].
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qzcb1.

Module Qzcb2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3.
Import Qz1c3 Qzc5e Qz1bf Qzac4 Qz63 Qz41a.
Theorem initialize_output_table {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_output,s)=(None,a) ->evaluate(clear_output,a)=(None,t) ->
let next:=heap_next hp(n2w 88) in
FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp) /\w2n hp+88<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\sponge_block_table t hdr.
Proof.
intros M P O Low T Alloc Clear next;destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Ma.
destruct(allocate_global_layout s a (strlit "bo") 88 hp (proj1 M)(proj1 P)(proj1(proj2 O)) ltac:(vm_compute;reflexivity) Alloc)as(_ & _ & _ & G).
pose proof(allocation_memory s a(strlit "bo")88 (proj1 M) Alloc)as Mem.
destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(clear_word_call a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity) eq_refl (proj1 Ma) L (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next hp(n2w 88)));lia) Body)as(Globals & Words).
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp));rewrite Globals;exact B|split;[exact Room|split]].
- unfold arena_pointers;change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals;exact Pa.
- split;[exact Oa|];apply(sponge_block_table_frame s (set_locals(locals a)mid) hdr hdr T (N.le_refl _)).
+ change(globals(set_locals(locals a)mid))with(globals mid);rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity.
+ rewrite(proj2(mapped_preserved _ _ _ _ Clear Ma));symmetry;exact(proj2 M).
+ intros addr _ Bound;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
End Qzcb2.

Module Qzcb3.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb1 Qzcb2 Qz1c3 Qzc5e Qzcac Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Theorem initialized_cleared_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists t hdr bo hp fp sp,reached Qz1e.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz1e.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End Qzcb3.

Module Qzcb4.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.

Import Qz1c6 Qz8c Qz17c Qz6a2 Qz6a3.
Import Qz6a7.
Import Qz6a8.
Import Qz6a5 Qz6a6.
Import Qz676 Qz670.
Record field_allocation:= { field_spec:record_table; field_start:word 64; field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F) base (lo hi:word 64) plan:Prop:=
match plan with
|[]=>w2n lo<=w2n hi
|f::more=>w2n lo<=w2n(field_start f) /\stored_record_table s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi /\allocated_fields s base(field_limit f)hi more end.
End Qzcb4.

Module Qzcb5.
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
Import Qz1c6 Qz6aa Qz3 Qz67 Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition builder_buffer_tail:prog 64:=Seq(allocated_global "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma builder_buffer_result {F}(s t:state 64 F) hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(builder_buffer_tail,s)=(Some(panSem.Return ret),t) ->
let stop:=heap_next hp(n2w 64) in heap_ptr_at t stop /\w2n hp+64<=w2n stop<=w2n heap_limit /\
aligned 3 stop /\memory t=memory s /\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold builder_buffer_tail in Run;destruct(returning_sequence(allocated_global "bal_key_buf" _) _ s t ret eq_refl Run) as(u & A & Tail).
destruct(returning_sequence(Assign Global(strlit "bal_index")(panLang.Const(n2w 0))) _ u t ret eq_refl Tail) as(z & Assign & End).
rewrite evaluate_eqn in Assign;cbn [evaluate_body eval] in Assign;destruct(is_valid_value _ _ _ _) in Assign;[injection Assign as <-|discriminate Assign].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
unfold allocated_global in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock s=?0) eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[[r|]fin] eqn:Body;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en fin (n2w 64) v C eq_refl Body) as(h & Hp & Room & Bound & -> & Mem & Gl).
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(HP:heap_ptr_at fin(heap_next hp(n2w 64))) by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim) Bound)|split;[unfold heap_next;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP ((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzcb5.

Module Qzcb6.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz515 Qz676.


Import Qzcb4 Qz6a5 Qz6a6 Qz8c5 Qz6a4 Qz385 Qz63.
Import Qz693 Qz5ba.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Definition global_table_constructor name size half:prog 64:=
Call(Some(Some(Global,name),None))(strlit "htab_new")(constructor_operands size half).
Lemma global_table_created {F}(s t:state 64 F) name hp size stride half:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
name<>strlit "heap_ptr" ->table_constructor_ok size stride half=true ->
evaluate(global_table_constructor name size half,s)=(None,t) ->
FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,created_table t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold global_table_constructor in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body constructor_operands extra.OPT_MMAP eval] in Run.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn [length map combine option.OPTION_BIND] in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st) in Run end.
destruct(evaluate(builder_new_body,en)) as[[r|]fin] eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _) in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
injection Run as <-.
destruct(returned_record_constructor en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body) as(-> & stop & Ptr & A & Bounds & Tab).
split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+ unfold heap_ptr_at;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+ split;[exact A|split;[exact Bounds|]].
eapply empty_owned_frame;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(fresh_table_keeps_cell en fin hp _ a M H Lim B Body).
Qed.
End Qzcb6.

Module Qzcb7.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz515 Qz676.


Import Qzcb4 Qz6a5 Qz6a6 Qz8c5 Qz6a4 Qz385 Qz63.
Import Qz693 Qz5ba.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qz6aa Qz1c6 Qz4d Qz9f.
Import Qzcb5 Qzcb6 Qz17c Qz6a3.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with []=>builder_buffer_tail|r::rs=>
Seq(global_table_constructor(builder_name r)(builder_size r)32)(builder_steps rs) end.
Definition builder_rows:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].


Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with []=>true|r::rs=>
negb(bool_decide(builder_name r=strlit "heap_ptr")) &&table_constructor_ok(builder_size r)(builder_stride r)32 &&
forallb(entry_ok(builder_name r)field_constructors)(functions guestAst) &&
keeps_key(builder_name r)field_constructors(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows builder_rows=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=
match rows with []=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop /\empty_owned_table s stop lo(builder_size r)(builder_stride r)no_segments /\
initialized_builder_tables s stop buf rs end.
Theorem builder_sequence_result {F} rows(s t:state 64 F) hp ret:
check_builder_rows rows=true ->mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(builder_buffer_result s t hp ret (proj1 M) H Lim Run) as(P & End & A & Mem & Buf).
exists hp,(heap_next hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn [check_builder_rows] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok] Closed] Keeps] & More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr") by(intro Bad;apply (proj2(bool_decide_spec _)) in Bad;congruence).
destruct(returning_sequence(global_table_constructor(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run) as(u & E & Tail).
destruct(global_table_created s u _ hp _ (builder_stride row)32 M H Low Lim Al Ne Ok E) as(G & (hi & Ptr & A & Room & Created) & Old).
destruct(IH u hi More (mapped_preserved _ _ _ _ E M) Ptr ltac:(lia) ltac:(lia) A Tail) as(buf & stop & Stop & Align & Heap & BufAl & End & Buf & Layout & Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+ exists hi;split;[rewrite(run_keeps_key _ _ Closed (builder_steps rs,u) (proj1(mapped_preserved _ _ _ _ E M)) Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(empty_owned_frame u t hi hi hp _ _ _ Created (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail)) Frame).
+ intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem builder_initialization {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(function_body guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->
exists buf stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf builder_rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(builder_sequence_result builder_rows s t hp ret builder_rows_checked). Qed.
End Qzcb7.

Module Qzcb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qz3b8 Qzc72.
Import Qz6a3 Qz6aa Qzcaf Qzcb0 Qzcb7 Qzcac Qz1c2 Qzc60 Qz63 Qzc76 Qzc75 Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Definition beacon_call_site:=checked_suffix "process_unchecked_system_transaction" bal_initialization_site.
Definition bal_call:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:bal_initialization_site=Seq bal_call(Seq panLang.Skip beacon_call_site).
Proof. reflexivity. Qed.
Lemma bal_site_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start bal_initialization_site s ->lower<=clock s ->guest_arenas s.
Proof. intros M B Prior Saved At Cut;eapply(paired_source_arena (before_call "bal_init") start s bal_initialization_site lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma returning_bal_table {F}(s t:state 64 F)hdr bo:
mapped s ->guest_arenas s ->block_output_layout s hdr bo ->evaluate(bal_call,s)=(None,t) ->block_output_layout t hdr bo.
Proof.
intros M (hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Tab) Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(builder_initialization en mid hp rv M (proj1 P)(proj1 O) Hi (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,en) (proj1 M) _ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(sponge_block_table_frame s (set_locals(locals s)mid) hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qzcb8.

Module Qzcb9.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb1 Qzcb2 Qz1c3 Qzcac Qzc5f Qz5f7 Qz5d5 Qz5d7 Qz458 Qz2dc Qz2e0.
Import Qz1bf Qza1 Qz1c1 Qz2f5 Qz4a Qz4f Qzc5e Qz184.
Import alignment.
Lemma output_request_count_zero {F} (s t:state 64 F) bo:
code s=guest_table ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->
evaluate(clear_output,s)=(None,t) ->
gas_cell t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Ptr in Args;injection Args as <-.
destruct(clear_word_call s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity) eq_refl C Look A Room Body) as (G & _).
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(zeroed_word_range 88 st mid bo ret ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl A Room Body) as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.


Theorem initialized_request_count_zero input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists t hdr bo hp fp sp,reached Qz1e.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\leaf_table_slot t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached Qz1e.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(heap_next bo(n2w 88)));lia).
assert(Z:gas_cell t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(allocate_output,s)=(None,?allocated),Clear:evaluate(clear_output,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(output_request_count_zero allocated t bo (proj1(mapped_preserved _ _ _ _ A Ms)) G Al Range Clear)end. }
assert(Word:leaf_table_slot t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms (reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ s) E3) E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply frame_slot_offset;lia).
apply heap_word_access;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End Qzcb9.

Module Qzcba.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz54 Qze0 Qz81 Qz67 Qz5 Qze1 Qz8c3 Qz1c6 Qz8c4 Qz8cc Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzab7 Qz8dd Qz906 Qz4f Qz4f8 Qz3ab Qz159 Qz31e Qze1.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Example account_heap_checked:tx_heap_env(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst guest_table tx_heap_env.
End Qzcba.

Module Qzcbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz675 Qz693 Qz385 Qz8c7 Qz8cb Qze1 Qz63.
Import Qzbfd Qz8f3.
Lemma block_read_owner_frame {F}(s t:state 64 F)base bs tab:
block_read_layout s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->block_read_layout t base bs tab.
Proof.
intros(Bs & Slot & B & Gap & TEnd & Shape) Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Same;[exact(proj2 Slot)|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Ready & Count & Twice & Min & Ak & An & Ao & End)].
+ left;apply(empty_header_transport s t base base tab _ _ _ Empty (N.le_refl _) Dom).
intros off O;unfold gas_cell;rewrite Same;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia].
+ right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High).
pose proof Ready as ((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
destruct Member as[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]];lia.
Qed.
End Qzcbb.

Module Qzcbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfd.
Import Qz693.
Lemma block_read_layout_larger {F}(s:state 64 F)hp next bs tab:block_read_layout s hp bs tab ->w2n hp<=w2n next ->block_read_layout s next bs tab.
Proof.
intros(B & Slot & Low & Gap & Fit & [Empty|Live]) H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(empty_owned_frame s s hp next tab 20 24 no_segments Empty H eq_refl);auto.
- right;destruct Live as(ks & ns & ord & half & pos & n & Ready & Lim & Count & Min & Ak & An & Ao & Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Qzcbc.

Module Qzcbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzab5 Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Theorem optional_return_block_slice {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout z limit bs tab ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(block_read_layout u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
apply(block_read_owner_frame b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia].
exact(run_keeps_key _ _ (proj1 Qzc49.block_pointer_after_init) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End Qzcbd.

Module Qzcbe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz67 Qz4f Qz159 Qz18 Qz1 Qz150 Qz708 Qz5bb Qz389 Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzab5 Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Theorem optional_return_memory_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->w2n hp<=w2n heap_limit ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z /\be t=be z /\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End Qzcbe.

Module Qzcbf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz54 Qze0 Qz81 Qz67 Qz5 Qze1 Qz8c3 Qz1c6 Qz8c4 Qz8cc Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import asm.
Import Qzab7 Qz8dd Qz906 Qz4f Qz4f8 Qz3ab Qz159 Qz31e Qze1.
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation codebody:=(function_body guestFn_get_code).
Local Abbreviation opttail:=(after_account_mark opt).
Import Qzcba Qzcbd Qzbfd.
Local Opaque guestAst guest_table tx_heap_env.
Import Qzcbe.
Lemma ext_return_code_memory {F} root (start ex ef:state 64 F) target ev:
reached root start ext ex ->code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
has_word lookup(strlit "addr")target /\state_frame ef=state_frame codefin /\
(forall low,mapped ex ->allocated_through low(globals ex) ->allocated_through low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & acc & endget & endext & A & L & GetAt & Get & Post & Tail & ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in * end.
assert(B:has_word get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args & pc & ls & rt & v & z & last & Args & Lk & OptAt & Body & _).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in * end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(after & Mark & OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
assert(Ac:has_word caller(strlit "addr")target)by(unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual & f & locs & sh & cv & fin & lastc & Ar & Look & CodeAt & Code & TailAt & TailEnd & TailExit).
assert(Cc:code caller=guest_table)by(change(code endget=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller (panLang.Load One(panLang.Op asm.Add [Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as <-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(direct_return_frame _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(tx_heap_env_sound low (strlit "get_account") account_heap_checked _ _ _ _ FirstLookup (dec_clock ex) endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(optional_return_block_slice get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(optional_return_memory_frame get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(code_row_from_account_return get endget hp acc M H Fit Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry owner tab stop O T Row).
Qed.
End Qzcbf.

Module Qzcc0.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz54 Qze0 Qz81 Qz67 Qz5 Qze1 Qz8c3 Qz1c6 Qz8c4 Qz8cc Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3ab Qzcba Qz8dd Qz4f Qz159 Qz895 Qz776 Qz1e Qz3b7 Qz3b8 Qzef Qz4a6 Qz32b Qz679 Qz40.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qzbfd.

Import Qzcbf.
Theorem reached_system_code_memory {F}(start wrapper:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached Qz1e.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(Qz8c4.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached system_body sys (after_account_mark(function_body guestFn_get_account_optional)) after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached system_body sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
(exists ready,reached system_body sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin) /\
(forall low,mapped ex ->allocated_through low (globals ex) ->allocated_through low (globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq Qz8c4.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_root system_body sys) First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached system_body sys (function_body guestFn_ext_code_of) entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(ext_return_code_memory _ entry entry fin target v (reached_root _ _) Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(function_body guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin)) in E;
pose proof(inner_exit_after_outer _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(lexical_clock _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End Qzcc0.

Module Qzcc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Definition beacon_call:=match beacon_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_beacon:=match beacon_call_site with Seq _ p=>p|_=>panLang.Skip end.
Definition beacon_args:=match beacon_call with panLang.Call _ _ args=>args|_=>[] end.
Example beacon_call_shape:beacon_call_site=Seq beacon_call after_beacon /\beacon_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")beacon_args.
Proof. split;reflexivity. Qed.
Lemma system_body_same_entry {F}(s t:state 64 F):code s=guest_table ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & H)|(p & u & E & Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(excluded_reach _ _ (proj1 header_excludes_system) q st _ _ (child_code _ _ _ _ C E) eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition after_beacon_return {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid /\globals t=globals mid /\reached after_beacon t sysbody sys.
Theorem beacon_system_entry {F}(b sys:state 64 F):mapped b ->reached beacon_call_site b sysbody sys ->
exists en,reached beacon_call_site b sysbody en /\globals en=globals b /\memory en=memory b /\memaddrs en=memaddrs b /\(en=sys \/after_beacon_return en sys).
Proof.
intros M R;destruct beacon_call_shape as(S & A);rewrite S in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)]]].
- match goal with H:evaluate(beacon_call,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qzcc1.

Module Qzcc2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcc1 Qzcb8 Qz55 Qz56 Qz2e9.
Definition history_call_site:=checked_suffix "process_unchecked_system_transaction" after_beacon.
Definition choose_history_hash:=match after_beacon with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Definition history_hash_init:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:
after_beacon=Dec(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site) /\
excludes_site system_body_marker outside_system choose_history_hash=true /\read_only no_reads choose_history_hash=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma history_table_path {F}(s sys:state 64 F):mapped s ->reached after_beacon s sysbody sys ->
exists at_history,reached after_beacon s history_call_site at_history /\reached history_call_site at_history sysbody sys /\
memory at_history=memory s /\globals at_history=globals s /\memaddrs at_history=memaddrs s /\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S & No & Read);rewrite S in R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & t & E2 & Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) choose_history_hash (set_var(strlit "lasth")val s) _ _ (proj1 M) No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(choose_history_hash,_)=(None,_) |- _=>pose proof(read_only_sound _ (@no_reads_sound F) _ Read (set_var(strlit "lasth")val s) _ _ (proj1 M) H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom & _ & Byte & _)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qzcc2.

Module Qzcc3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc1 Qzcc2 Qz54.
Definition after_system_return {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\state_frame t=state_frame mid /\clock t=clock mid /\reached (Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t /\reached tail t sysbody sys.
Theorem direct_system_entry {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\state_frame en=state_frame b /\(en=sys \/after_system_return args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(system_body_same_entry (set_locals ls(dec_clock t)) sys (proj1 M) Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached (Seq call q) b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
+ split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition history_call:=match history_call_site with Seq p _=>p|_=>panLang.Skip end.
Definition after_history:=match history_call_site with Seq _ q=>q|_=>panLang.Skip end.
Definition history_args:=match history_call with panLang.Call _ _ args=>args|_=>[] end.
End Qzcc3.

Module Qzcc4.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Theorem initialized_beacon_call_table input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b hdr bo,reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_output input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & At & From & Bo & Low & Room & P & O & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(output_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End Qzcc4.

Module Qzcc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz44a Qz4 Qz81 Qze1 Qz3 Qz5 Qze3 Qz603 Qz5bd Qz604 Qz318 Qz1e Qz450 Qz18 Qz173 Qz679 Qz54 Qz1da Qz204.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz8b9 Qz8d4 Qz8bc.
Local Abbreviation site:=block_creation.
Example block_before_fork_check:forallb(excluded_entry block_allocation_mark fork_startup)(functions guestAst)=true /\
init_spine block_allocation_mark fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\block_allocation_mark site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start site s ->
exists u v ret last,reached Qz1e.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last site s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main site s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz1e.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal (@globals 64 F) Frame)|split;[exact Rest|exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qz17c Qz319 Qz8b9 Qz8bc Qz5bd Qz3 Qz5 Qz1e Qz18 Qz81 Qz318 Qz5be Qz3ae Qz2f0 Qz3ac Qz3ad Qz333 Qz2db Qz31e Qz31b Qz2f1 ProtectedGlobal Qz4f Qz3ab.
Example block_target_heap_checks:
forallb(excluded_entry block_allocation_mark Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_creation_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start site s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(block_creation_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct block_target_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ block_allocation_mark Table Marks Pure _ _ _ Post (proj2(proj2(proj2 block_before_fork_check)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qzcc5.

Module Qzcc6.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.

Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6 Qz3ab.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Definition target_functions key:=forallb(Qz17c.entry_ok key after_fork_routine)(functions guestAst).
Example target_functions_all:forallb target_functions system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_fields key:=keeps_key key after_fork_routine block_state_fields.
Example target_fields_all:forallb target_fields system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_attempt key:=keeps_key key after_fork_routine initialized_attempt_tail.
Example target_attempt_all:forallb target_attempt system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_bs key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb target_not_bs system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition target_not_heap key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb target_not_heap system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma negb_target_neq a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qz17c.entry_ok functions keeps_key after_fork_routine block_state_fields initialized_attempt_tail system_target_globals.
Lemma system_target_frames key:List.In key system_target_globals ->
forallb(Qz17c.entry_ok key after_fork_routine)(functions guestAst)=true /\
keeps_key key after_fork_routine block_state_fields=true /\keeps_key key after_fork_routine initialized_attempt_tail=true /\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall target_functions system_target_globals)) target_functions_all key Member)|split;[exact((proj1(forallb_forall target_fields system_target_globals)) target_fields_all key Member)|split;[exact((proj1(forallb_forall target_attempt system_target_globals)) target_attempt_all key Member)|split;[exact(negb_target_neq key(strlit "bs") ((proj1(forallb_forall target_not_bs system_target_globals)) target_not_bs_all key Member))|exact(negb_target_neq key(strlit "heap_ptr") ((proj1(forallb_forall target_not_heap system_target_globals)) target_not_heap_all key Member))]]]].
Qed.
Lemma other_global_alloc_key (gs:fmap varname(v 64))key (hp bs:word 64):
key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End Qzcc6.

Module Qzcc7.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.

Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6 Qz3ab.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Definition older_system_target {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Theorem state_init_after_system_target {F}(start s t:state 64 F) ret key:
mapped start ->base_addr start=n2w sourceBase ->List.In key system_target_globals ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->older_system_target t key.
Proof.
intros M Base Member Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_creation_target start u key M Base Visit Member)as(ptr & W & Low & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(system_target_frames key Member)as(Stable & Kept & _ & NB & NH).
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Stable (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
End Qzcc7.

Module Qzcc8.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Qz7c1 Qz44f Qz1 Qzab6 Qz8e6 Qz4a6 Qz3b7 Qz4a5.
Import Qz8c7.
Import Qz8d4 Qz8df.
Lemma before_block_nibble {F} a b(s u:state 64 F):List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true ->code s=guest_table ->
block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark before_database_calls a=true ->
reached(Seq a b)s block_creation u ->exists t,evaluate(a,s)=(None,t) /\reached b t block_creation u.
Proof.
intros Early C Off Clean Path;assert(Mark:block_allocation_mark block_creation=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem block_creation_nibble {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start block_creation u ->
exists buf,FLOOKUP(globals u)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry block_creation u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_block_nibble first_initializer _ entry u Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_block_nibble sha_start _ a u Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_block_nibble sponge_start _ b u Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_block_nibble mpt_ssz_start _ c u Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_block_nibble mpt_start _ d u Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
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
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ block_allocation_mark (proj2 block_record_floor_checks) Marks Writes Floor block_creation u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qzcc8.

Module Qzcc9.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.

Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6 Qz3ab.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.
Definition allocated_before_block {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem permanent_word_before_block {F}(start s t:state 64 F)ret key bytes allow:
mapped start ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
(forall u,reached Qz1e.entry_call start block_creation u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\allocated_through(w2n ptr+bytes)(globals u)) ->
forallb(Qz17c.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow block_state_fields=true ->
key<>strlit "bs" ->key<>strlit "heap_ptr" ->allocated_before_block t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr & W & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(run_keeps_key _ _ Closed (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) Kept _ _ Init);cbn[snd];rewrite G,(other_global_alloc_key _ _ _ _ NB NH);exact W.
Qed.
Theorem state_init_after_nibble {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->allocated_before_block t nibble_key 64.
Proof.
intros M B At Run;apply(permanent_word_before_block start s t ret nibble_key 64 after_mpt_calls M At Run (fun u R=>block_creation_nibble start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End Qzcc9.

Module Qzcca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qz8f2.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->installed_key_address st.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run).
Qed.
Theorem initialized_system_key_address input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qzcca.

Module Qzccb.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qzab8 Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785 Qz770.

Import Qz631 Qz4f8 Qz3ab Qz7ce Qz170 Qz51 Qz17c Qzab7 Qz50 Qzacd Qzace Qz42 Qz32b.
Local Abbreviation row s owner tab stop:=(code_row_at s owner tab stop \/observed_code_row s owner tab stop).
Import Qz61c Qz5ba.
Definition warm_alloc_calls:=Eval vm_compute in grow_preparation 10 [strlit "htab_new"].
Definition warm_alloc_member f:=existsb(fun g=>bool_decide(f=g))warm_alloc_calls.
Example warm_constructor_checks:forallb(Qz17c.entry_ok(strlit "ts")warm_alloc_member)(functions guestAst)=true /\
keeps_key(strlit "ts")warm_alloc_member(function_body guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qzad1 Qz51.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(code_row_older_memory s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E))] end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(code_row_older_memory (set_locals ls(dec_clock s)) z msg owner tab stop);try assumption.
* exact(run_keeps_key _ _ (proj1 warm_constructor_checks) (function_body guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks) _ _ Run).
* intros a Low;eapply(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last (_ & _ & _ & Row) (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End Warm.
End Qzccb.

Module Qzccc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8e6 Qz32a Qz8c7 Qz8e9 Qz8cb.
Example block_pointer_after_init:
forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true /\keeps_key(strlit "bs")after_init_name initialized_attempt_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_fresh_storage_workspace {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
exists buf base,heap_ptr_at sys base /\w2n buf+64<=w2n base /\
forall p en,reached (function_body guestFn_process_unchecked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ Reach)as Cs.
destruct(initialized_tail_storage_key start st M B Reach)as(buf & Buf & Floor).
assert(At:reached initialized_attempt_tail st Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(observed_output_floor fresh_tx_site initialized_attempt_tail st sys Qz8c7.fresh_tx_call (w2n buf+64) fresh_tx_writers_exclusion Cs (proj1(proj2 initialized_tail_checked)) Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ Cs Stable (reached_trans _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End Qzccc.

Module Qzccd.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785.
Import Qz3ab Qz5ba.
Import Qzad0 Qz4a0 Qz4d.
Import Qzad1 Qzccc Qz6ad Qzab8 Qz770 Qzbfd Qzcbb.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Definition ctor (env:bool):=if env then function_body guestFn_te_new else function_body guestFn_msg_new.
End Qzccd.

Module Qzcce.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz8d6.
Import Qz8dd Qz895.
Import Qzaa1.

Import Qzab8 Qz8cf Qz8ce Qz4f9 Qz4a6 Qz173.

Import Qzaca Qzac9 Qzacb Qz785 Qz770.

Import Qz631 Qz4f8 Qz3ab Qz7ce Qz170 Qz17c Qzab7 Qz50 Qzacd Qzace Qz42 Qz32b.
Import Qz61c Qz5ba.
Import Qzad1 Qz51.
Import Qzccd Qzccc Qzbfd Qzcbb.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_through(w2n msg)(globals s) /\block_read_layout s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s system_route last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:fixed_offset(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ E M)|split;[unfold has_word;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(block_read_owner_frame s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia) E))] end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)system_route_mark(DecCall bind sh(strlit "htab_new")args tail)system_route ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last (M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u Unique (proj1 M) Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
apply(More (set_var bind ret(set_locals(locals s)z)) last);[|exact Tail];split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) z (function_body guestFn_htab_new) (Some(panSem.Return ret)) _ ltac:(vm_compute;reflexivity) M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(block_read_owner_frame (set_locals ls(dec_clock s)) z limit bs tab R);[|exact D|exact Byte|].
* exact(run_keeps_key _ _ (proj1 Qzccc.block_pointer_after_init) (function_body guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) eq_refl _ _ Run).
* intros a Above Low;eapply(fresh_table_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M P Hi ltac:(lia) Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame after_message_fields system_address_table_binding.
Proof.
change(warm_route_frame [binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip system_route)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End BlockWarm.
End Qzcce.

Module Qzccf.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qz3b7 Qz8d7 Qzbfd Qzcbc.
Import Qz8f2 Qzcca Qzaa1 Qz8dd Qzccb.
Import Qz8cc Qz895.
Theorem initialized_beacon_key_table_or_return input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists first buf,reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)first /\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\sponge_block_table first buf /\
(first=sys \/after_beacon_return first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(initialized_beacon_call_table input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b & hdr & bo & Visit & Next & Bo & Low & (hp & Ptr & End & Hi) & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_system_entry b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & G & Mem & Dom & Which).
assert(T:sponge_block_table first hp)by(apply(sponge_block_table_frame b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)first)by exact(reached_trans _ _ _ _ _ _ Visit At).
destruct(initialized_system_key_address input ctxt s0 k first _ first D R (reached_root _ _))as(owner & B & K).
destruct T as(bs & tab & Bs & Slot & Lo & Gap & Fit & _ & Tight & Empty);rewrite Bs in B;injection B as <-.
exists first,(block_key_address bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.


Import Qzcce.
End Qzccf.

Module Qzcd0.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qz3b7 Qz8d7 Qzbfd Qzcbc.
Import Qz8f2 Qzcca Qzaa1 Qz8dd Qzccb.
Import Qz8cc Qz895.
Import Qzccf Qzc01.
Definition system_key_region(buf b:word 64)(len:N):=b=buf /\len=64.
Definition system_input_table {F}(s:state 64 F)(owner buf:word 64):=
88<=w2n buf /\exists bs tab,owned_block_read_layout s owner bs tab (system_key_region buf).
End Qzcd0.

Module Qzcd1.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcc4 Qzcc1 Qzcb8 Qzcaf.
Import Qzcc2 Qzcc3 Qz54.
Import Qzcd0 Qzc01 Qzc05 Qzccc Qzcca Qz8f2.
Definition system_table_state {F}(s:state 64 F):=exists hp buf,heap_ptr_at s hp /\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\system_input_table s hp buf.
End Qzcd1.

Module Qzcd2.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189 Qz501.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz53f.
Import Qz63b Qz530 Qz5b0 Qz5b1 Qz5a4.
Import Qz52d Qz594 Qz502 Qz5b3 Qz54c.
Import Qz63c Qz63e Qz62d Qz378.
Import Qz63a Qz6cc.
Theorem growing_internal_high {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,array_ranges tab ns ord (2*cap) /\w2n heap<=w2n ns /\leaf_table_slot t tab 40 ns) /\
(forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.


assert (Fit:growth_fits cap stride /\ allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros d [->|[->| ->]];change (dimword 64) with 18446744073709551616;nia. }
destruct Fit as [Fit Large].
assert(Slots:growth_leaf_slots entry tab size pos) by (split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(grown_node_table_layout entry z tab heap idx size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n idx));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
pose proof Lz as (Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect pre fin tab ns idx bit ret Tp (bind_same _ _ _) Bp Ns Tail) as(Id & Domains & Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|]. split;[pose proof Lz as(_ & _ & Space & _);lia|split].
+ change(memaddrs fin (tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+ pose proof(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(_ & _ & Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell High;transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
apply(outside_array_excludes_node tab ns ord (2*cap) idx cell Range ltac:(lia));right;destruct Range as(_ & NR & OR);lia.
+ apply(node_allocation_external entry z tab heap cap stride idx _ (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node cell (or_intror High)).
intros off A E;apply(f_equal w2n)in E;unfold growth_header_offset in A;rewrite frame_slot_offset in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qzcd2.

Module Qzcd3.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.
Import Qz583 Qz18c Qz5a4 Qz5a5.
Import Qz5b3 Qz5b0.
Import Qz63e Qz63f Qz62d Qz378 Qz63d.
Import Qz640 Qz540 Qz641 Qz5bb.
Import Qzcd2 Qz5b1.
Theorem internal_resize_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_high entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
intros cell High;transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(right;destruct Range as(_ & NR & OR);lia).
eapply(relink_outside_regions pre fin tab ns ord (2*cap) ni nl n p ret cell Range ltac:(intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia) NodeOut ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].

- exact(Frame cell High).
Qed.
Theorem edge_pair_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & Globals & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros cell High;transitivity(memory pre cell).
- assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_high pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell High).
- apply(unused_leaf_outside_table entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia) Pos Lay Call);right;change(w2n heap_limit)with 2952790016 in High;lia.
Qed.
End Qzcd3.

Module Qzcd4.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz592 Qz582 Qz577 Qz581 Qz54a.
Import Qz5a4 Qz5a6.
Import Qz5b4 Qz5b0.
Import Qz642 Qz640 Qz378 Qz62d.
Import Qzcd3.
Theorem searched_pair_high {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M T D V Key Cut Leaf Parts Query Opp Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell High;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
assert(Hpu:heap_ptr_at u heap) by(change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u) by(change(mapped(state_frame u));rewrite Fr;exact M).
destruct(N.lt_ge_cases(w2n next)cap)as[Free|Edge].
- apply(allocated_pair_outside u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia) Pos BN BP Mu Tu Du Vu I P Tail);right;change(w2n heap_limit)with 2952790016 in High;lia.
- exact(edge_pair_high u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min ltac:(lia) Pos BN BP Mu Tu Du Vu I P Tail cell High).
Qed.
End Qzcd4.

Module Qzcd5.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ae Qz5a4.
Import Qz5b5 Qz5b0 Qz5b3.
Import Qz643 Qz640 Qz63e Qz644 Qz5ad Qz378 Qz62d.
Import Qzcd4.
Theorem comparison_high_cell {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros cell High;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(existing_value_keeps_cell pre fin nodes leaf value (Some(panSem.Return ret)) cell).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) ltac:(right;destruct Range as(_ & NR & OR);lia));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros cell High;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_high pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) Side Opp Path New cell High).
Qed.
Theorem public_set_high_cell {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap ->w2n pos<cap ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Min Hp Low Lim M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
intros cell High;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(comparison_high_cell st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact High.
Qed.
End Qzcd5.

Module Qzcd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz44f Qzbfd Qzcd5.
Theorem block_mark_dispatch_words {F}(s t:state 64 F)buf bs block hp ret:
mapped s ->block_read_layout s buf bs block ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n buf+24<=w2n hp ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M (Bs & Slot & Low & Gap & Fit & [Empty|Live]) H Hi Len Run.
- destruct(empty_block_read_frame s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_ & _ & Keep);split;intros;apply Keep;lia.
- destruct(returning_block_mark s t bs block ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Addr & T & K & V & Call).
change(live_heap_table(state_frame s)buf block 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n sponge_frontier)by(vm_compute;discriminate).
split;intros;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
+ refine(setter_segment_frame en fin block ks ns ord pos 20 24 (2*half) next hp key (n2w 1) rv buf (w2n hp-w2n buf) Me He ltac:(lia) Hi ltac:(lia) T K V _ ltac:(lia) ltac:(lia) ltac:(lia) _ Call a _).
* right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
* unfold table_outside_segment,segment_apart;repeat split;lia.
* unfold contained_word;lia.
+ eapply(public_set_high_cell en fin block hp ks ns ord pos 20 24 (2*half) next _ key rv Ready (proj1 Range)(proj2 Range) ltac:(lia) ltac:(lia) He ltac:(lia) Hi Me T V K (or_introl(or_introl eq_refl)) Call);assumption.
Qed.
End Qzcd6.

Module Qzcd7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz44f Qzbfd Qzcd5.
Import Qzc02 Qzc01 Qzc00 Qzcd6.
Lemma enlarge_block_cap {F}(s:state 64 F)cap hp bs tab owns:
owned_block_read_layout s cap bs tab owns ->w2n cap<=w2n hp ->owned_block_read_layout s hp bs tab owns.
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows) More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k & n & o & h & L & H & E & Min & Ak & An & Ao & End & Sep)|(k & n & o & h & pos & next & Sep & R & Range & Count & Min & Ak & An & Ao & End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem owned_block_mark_words {F}(s t:state 64 F)cap bs tab hp ret owns:
mapped s ->owned_block_read_layout s cap bs tab owns ->w2n cap<=w2n hp ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,contained_word b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs & Slot & Low & Gap & Fit & Apart & Rows).
destruct(returning_block_mark s t bs tab ret (proj1 M) Bs Slot Run)as(en & fin & rv & actual & Entry & Exit & _ & T & K & V & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
change((empty_owned_table(state_frame s)cap tab 20 24 owns \/owned_heap_table(state_frame s)cap tab 20 24 (separated_segments owns tab 24)))in Rows;rewrite <-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks & ns & ord & half & L & Hd & E & Half & _ & _ & _ & _ & Sep)|(ks & ns & ord & half & pos & next & Sep & R & Range & Count & Half & _)].
- refine(setter_segment_frame en fin tab ks ns ord (n2w 0) 20 24 (2*half)(n2w 1) hp actual(n2w 1)rv b n Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo Min End (Sep b n Seg) Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo Min End (Sep b n Seg) Call a Cell).
right;split;[unfold table_key_width;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End Qzcd7.

Module Qzcd8.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz44f Qz8e9.
Import Qz8de Qz385 Qz63 Qz2ef Qz6ad Qz17c Qz31b Qz5d5 Qz5f7 Qz318 Qz459 Qz454 Qz330.
Example fresh_call_visible:
forallb(excluded_entry fresh_tx_site arena_family)(functions guestAst)=true /\
keeps_key(strlit "bs") after_init_name Qz8c7.fresh_tx_call=true /\
forallb(Qz17c.entry_ok(strlit "bs")after_init_name)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzcd8.

Module Qzcd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz8de Qz66f Qz5ad.
Theorem empty_account_mark_older_words {F}(s t:state 64 F) owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n heap_limit ->
stored_record_table s owner src frontier (Build_record_table 8 20 24 32) ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit (Slot & Sh & First) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) no_segments)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size (Build_record_table 8 20 24 32))(record_stride (Build_record_table 8 20 24 32)) cap (n2w 1) hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) Limit ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame (n2w 88) (w2n owner-88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem live_account_mark_older_words {F}(s t:state 64 F) owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n heap_limit ->
leaf_table_slot s owner 8 src ->live_heap_table s frontier src 20 24 ->w2n src+88<=w2n frontier ->
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(live_heap_table(state_frame s)frontier src 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as ((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord pos 20 24 cap next hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) Limit ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame (n2w 88) (w2n owner-88));unfold contained_word;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End Qzcd9.

Module Qzcda.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz906 Qz184 Qz8c2 Qz158 Qz81 Qze0 Qz680 Qz682 Qz8c3 Qz1c6 Qz8c4 Qz8c5 Qz54.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Lemma second_mark_reached_lookup {F} root (start s t:state 64 F) owner tab target ret:
reached root start optional_tail s ->code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 16 tab ->
root_known_empty s tab ->has_word s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
exists m z f v,has_word m(strlit "addr")target /\state_frame m=state_frame s /\evaluate(mark_read_call 8 "addr",m)=(None,z) /\reached root start (after_account_mark pre) z /\evaluate(after_account_mark pre,z)=(Some(panSem.Return v),f) /\state_frame t=state_frame f.
Proof.
intros At C G Field Empty K Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
change(extra.OPT_MMAP(eval s)[record_table_load(strlit "ts")16;Var Local(strlit "addr")]=Some vs) in A.
cbn [extra.OPT_MMAP]in A;rewrite(record_table_loaded s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid val C Get)as Frame;
pose proof(empty_get_returns st mid tab target val C eq_refl eq_refl Empty Get)as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:has_word after(strlit "addr")target)by(unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn [evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP guest_table(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(unary_forward_return root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db) Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qzcda.

Module Qzcdb.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz184 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e Qzd4.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz8c3 Qz1c6.
Import Qz8c4 Qz680 Qz682.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz8d5 Qz173.
Import Qz8d7 Qze0.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem block_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start block_lookup_tail s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_block_read before /\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(get_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_block_read) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz81.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End Qzcdb.

Module Qzcdc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8c3 Qz3 Qz76 Qz334 Qz3ab Qz335 Qz64c.
Definition mark_heap_helpers:=insertion_heap_helpers++[strlit "htab_set"].
Definition mark_heap_table:=fold_left add_arena_routine mark_heap_helpers allocator_only.
Example mark_heap_checks:
arena_check mark_heap_table (mark_read_call 8 "addr")=true /\
arena_check mark_heap_table (function_body guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma mark_heap_credit {F} low p: arena_check mark_heap_table p=true ->
@credit_effect(allocated_through low) F p.
Proof.
intros Check;refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ Check).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) mark_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.
End Qzcdc.

Module Qzcdd.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad.
Import Qza9f.
Lemma first_account_mark_globals {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).
destruct(ProofBatch0048.Qza9f.confined_first_mark mark after owner hp src frontier (Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia) ltac:(lia) ltac:(cbv [record_offset];lia) Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal (@globals 64 F) E).
Qed.
End Qzcdd.

Module Qzcde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz55 Qz4f5 Qz81 Qz906 Qze1 Qz18 Qz67 Qze3 Qz40.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix (mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None
|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None
|_=>None end.
Theorem reached_read_prefix {F} (Env:@read_env F allow) mark p target:
find_read_prefix mark p=Some target ->forall (s t:state 64 F) val,code s=guest_table ->
evaluate(p,s)=(Some(panSem.Return val),t) ->
memory_globals t=memory_globals s \/exists en last,reached p s target en /\evaluate(target,en)=(Some(panSem.Return val),last) /\
memory_globals en=memory_globals s /\memory_globals t=memory_globals last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;
try (lazymatch type of Found with Some _=Some _=>injection Found as <-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]] end);
try (lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+ injection Run as -> <-;left;exact(arithmetic_read_only_sound _ Env p1 Check _ _ _ C One).
+ pose proof(arithmetic_read_only_sound _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val (eq_trans(evaluate_code_invariant _ _ _ _ One) C) Run)as[Same|(en & last & At & Tail & Before & After)].
* left;exact(eq_trans Same Data).
* right;exists en,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)as(vs & body & ls & rt & rv & z & u & Args & Lookup & _ & Call & Post & Tail & Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in * end.
assert(B:memory_globals bound=memory_globals s)by exact Data.
assert(E:memory_globals t=memory_globals u)by exact(f_equal (@memory_globals F) Exit).
assert(Cb:code bound=guest_table)by(change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en & last & At & Ev & Before & After)].
+ left;now rewrite E,Same,B.
+ right;exists en,last;split;[exact(reached_trans _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition code_key_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition code_key_prefix:=match find_read_prefix (arithmetic_reader 8) code_key_binding (function_body guestFn_get_code) with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix (arithmetic_reader 8) code_key_binding(function_body guestFn_get_code)=Some code_key_prefix /\code_key_binding code_key_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzcde.

Module Qzcdf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Definition after_code_insert:=match code_key_prefix with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:
code_key_prefix=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(mark_read_call 40 "k")after_code_insert) /\
arithmetic_read_only(arithmetic_reader 8)after_code_insert=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initial_code_table_after_lookup {F}(s t:state 64 F)hp owner tab stop buf ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\(code_row_at t owner tab stop \/observed_code_row t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(code_row_same_data _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0048.Qza9f.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
split;[unfold heap_ptr_at;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(observed_code_same_data _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Write)as(_ & _ & Bm & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End Qzcdf.

Module Qzce0.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Import Qz44f Qz8e9.
Import Qz8de Qz385 Qz63 Qz2ef Qz6ad Qz17c Qz31b Qz5d5 Qz5f7 Qz318 Qz459 Qz454 Qz330.
Import Qzbfd.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import words.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz189 Qz640 Qz63e Qz5ad.
Import Qza9f.
Import Qz8de Qzcd9 Qzcdd Qz8d8 Qz8d6 Qz17c.
Import Qzcd8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8f3 Qz44f.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->sponge_block_table s limit ->sponge_block_table t limit.
Proof.
intros(G & Dom & End & Mem) Fit L;apply(sponge_block_table_frame s t limit limit L (N.le_refl _) G Dom).
intros a Low High;apply Mem;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem fresh_call_block_frame {F}(start s t:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_site start s Qz8c7.fresh_tx_call lower (proj1 fresh_call_visible) fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base & fp & sp & Ptr & Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qz8c7.fresh_tx_call M B eq_refl Site)as(other & H & Low & Fit & Al).
change(heap_ptr_at s base)in Hp;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof Run as Whole.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some []=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(heap_transaction_record_tables en z base v Ms Hp (conj Low Fit) Exec)as(Ts & _)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(run_keeps_key _ _ (proj2(proj2 fresh_call_visible)) (Qz8c7.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible)) _ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v a Ms Exec base fp sp Ptr Ord End)as(h & _ & _ & _ & Keep);exact Keep end.
Qed.
Lemma first_account_mark_block_frame {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_record_geometry start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(state_frame mid)owner (heap_next owner(n2w 72)) hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:heap_ptr_at mark hp)by(change(heap_ptr_at(state_frame mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(state_frame mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",mark) (proj1 Map) eq_refl _ _ Mark);reflexivity.
- apply(empty_account_mark_older_words mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End Qzce0.

Module Qzce1.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qzbfd Qzcbc.

Import Qzce0 Qz8f3 Qz44f.
Import Qzcbb Qzc01 Qzc05.
Lemma block_prefix_trans {F}(s t u:state 64 F)hp:
block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G & D & B & M)(G' & D' & B' & M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma prefix_keeps_owned_block {F}(s t:state 64 F)owner cap bs tab owns:
block_prefix_frame s t owner ->w2n cap<=w2n owner ->owned_block_read_layout s cap bs tab owns ->owned_block_read_layout t cap bs tab owns.
Proof.
intros(G & D & B & M) Bound Rows;pose proof Rows as(_ & _ & Floor & _).
apply(block_middle_frame s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem two_marks_older_block_words {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qz8c7.fresh_tx_call,sys)=(None,mid) ->state_frame mark=state_frame mid ->
has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
state_frame second=state_frame after ->has_word second(strlit "addr")target ->evaluate(mark_read_call 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at second hp ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
heap_ptr_at sys owner /\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_call_block_frame start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
split;[exact Ptr|intro Floor].
pose proof(first_account_mark_block_frame start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame (state_frame mark)(state_frame after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(block_prefix_trans sys mid second base FreshKeep F1)).
destruct(ProofBatch0048.Qza9f.confined_first_rows start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(heap_ptr_at(state_frame second)hp)in H;rewrite Frame in H;change(heap_ptr_at after hp)in H;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
apply(block_prefix_trans sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(run_keeps_key (strlit "bs") setter_member (proj1(block_read_keys _ (or_intror eq_refl))) (mark_read_call 8 "addr",second)(proj1 Me) eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto) ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
apply(live_account_mark_older_words second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact H|change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Qzce1.

Module Qzce2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzcd1 Qzcd0 Qzcd7 Qzce1 Qzce0 Qz8c7 Qz31b Qz5d5 Qz6ad Qz6ac Qze1 Qz1e Qz450 Qz679.


Lemma block_table_fields_frame {F}(s t:state 64 F)hp bs tab owns:
owned_block_read_layout s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->owned_block_read_layout t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape) G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(empty_header_transport s t hp hp tab _ _ _ Empty (N.le_refl _) Dom).
intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;apply(owned_table_word_frame s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qzce2.

Module Qzce3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz4a Qz50 Qz51 Qz1c Qz1c6 Qzce2 Qz1 Qzcd1 Qzc01 Qz4f.
Open Scope N_scope.
Local Opaque evaluate.
Definition ancestor_addr (off:N):exp 64:=Op Add [Var Global(strlit "bs");panLang.Const(n2w off)].
Definition ancestor_frame (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->
w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_store off e:off<72 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_frame(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma ancestor_if g p q:ancestor_frame p ->ancestor_frame q ->ancestor_frame(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_seq p q:ancestor_frame p ->ancestor_frame q ->ancestor_frame(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.
Definition ancestor_prefix:=match function_body guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma ancestor_prefix_frame:ancestor_frame ancestor_prefix.
Proof.
apply ancestor_if;[apply ancestor_seq|apply ancestor_if].
- apply(ancestor_store 56);[reflexivity|intros;eexists;reflexivity].
- apply(ancestor_store 64);[reflexivity|intros;eexists;eassumption].
- apply(ancestor_store 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_return_frame {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->
w2n bs+72<=w2n a ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_prefix_frame _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.
Import Qz159.
End Qzce3.

Module Qzce4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz1 Qz54 Qze0 Qz81 Qz67 Qz5 Qze1 Qz8c3 Qz1c6 Qz8c4 Qz8cc Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3ab Qzcba Qz8dd Qz4f Qz159 Qz895 Qz776 Qz1e Qz3b7 Qz3b8 Qzef Qz4a6 Qz32b Qz679 Qz40.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qzbfd.

Import Qzcbf.
Import Qz8bd.
Local Abbreviation checked_body:=(function_body guestFn_process_checked_system_transaction).
Definition checked_after_fresh:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition checked_after_code:=match checked_after_fresh with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition checked_after_code_path:=[seq_second;binding_tail].
Theorem checked_invocation_code_entry {F}(start sys wrapper:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start checked_body sys ->follows_route forward_path checked_body sys forward_site wrapper ->
exists mid ex ef target ev mark after,
reached Qz1e.entry_call start checked_body sys /\follows_route(seq_second::binding_tail::checked_after_code_path)checked_body sys forward_site wrapper /\evaluate(Qz8c4.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
reached checked_body sys (after_account_mark(function_body guestFn_get_account_optional)) after /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached checked_body sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\has_word lookup(strlit "addr")target /\
(exists ready,reached checked_body sys checked_after_code ready /\follows_route checked_after_code_path checked_after_code ready forward_site wrapper /\state_frame ready=state_frame codefin) /\
(forall low,mapped ex ->allocated_through low (globals ex) ->allocated_through low (globals lookup)) /\
(forall hp limit bs tab,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->w2n limit<=w2n hp ->block_read_layout result limit bs tab ->
exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\block_read_layout lookup limit bs tab) /\
(forall hp,mapped ex ->heap_ptr_at result hp ->w2n hp<=w2n heap_limit ->exists next,heap_ptr_at lookup next /\w2n hp<=w2n next<=w2n heap_limit /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->heap_ptr_at ex hp ->w2n hp<=w2n heap_limit ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at result owner tab stop ->code_row_at lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::checked_after_code_path)
(Seq Qz8c4.fresh_tx_call checked_after_fresh)sys forward_site wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_root checked_body sys) First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]checked_after_code)
mid checked_after_code z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached checked_body sys (function_body guestFn_ext_code_of) entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(ext_return_code_memory _ entry entry fin target v (reached_root _ _) Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(reached_trans _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(function_body guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin)) in E;
pose proof(inner_exit_after_outer _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(lexical_clock _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(reached_trans _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End Qzce4.

Module Qzce5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz675 Qz693 Qz385 Qz8c7 Qz8cb Qze1 Qz63.
Import Qzbfd Qz8f3.
Import Qzc03.
Definition separated_address_row {F}(s:state 64 F)(owner tab stop ct ce:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\leaf_table_slot s owner 8 tab /\
w2n owner+72<=w2n tab /\w2n tab+88<=w2n ct /\w2n ct+88<=w2n ce /\w2n ce<=w2n stop /\
owned_heap_table s stop tab 20 24 (around_code ct ce).
Lemma separated_address_frame {F}(s t:state 64 F)owner tab stop ct ce:
separated_address_row s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->
separated_address_row t owner tab stop ct ce.
Proof.
intros(Ts & Slot & O & T & C & H & ks & ns & ord & half & pos & next & Ex & Ready & Count & Twice & Min & Ak & An & Ao & End) G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Same;[exact(proj2 Slot)| | |left];rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(frame_routed_table s t tab ks ns ord 20 24 3 (2*half) pos next Ready (proj2 Count) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Lo & Hi).
pose proof Ready as((Lay & _) & _);pose proof(table_segments_fit s tab ks ns ord pos 20 24 (2*half) stop Lay End seg len Member)as Fits.
pose proof Lay as((NF & NE & _) & KF & KE & _).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End Qzce5.

Module Qzce6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Theorem initialized_block_target input ctxt s0 k st key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->List.In key system_target_globals ->older_system_target st key.
Proof.
intros D start Site Member.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_system_target start _ _ _ key M (declaration_base _ _ _ D) Member E Run).
Qed.
Theorem initialized_system_target_before_block input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->has_word sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(system_target_origin start sys ptr C Root Ptr)as(key & Member & Target).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_target input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(path_code _ _ C _ _ Visit)as Cs;destruct(system_target_frames key Member)as(Stable & _ & Kept & _).
rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From));exact B|exact Fit].
Qed.
End Qzce6.

Module Qzce7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ee Qz8f2 Qz6ac.
Theorem initialized_storage_key_table input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\sponge_block_table st buf.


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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_table_before_key _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(owner & lo & buf & G & Buf & Low & tab & stop & First & (Slot & Foot & Empty) & High & _).
destruct(state_init_after_sponge start _ _ _ M (declaration_base _ _ _ D) E Run)as(bs & Bs & Sb);rewrite G in Bs;injection Bs as <-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run)as(bs & Bg & K);rewrite G in Bg;injection Bg as <-;rewrite Buf in K;injection K as Eq.
assert(T:empty_owned_table last buf tab 20 24 no_segments)by(apply(empty_header_transport _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite <-Eq;split;[lia|exact T]].
Qed.
Import Qz8ea Qz32a Qz876 Qz8e6 Qz32b.
End Qzce7.

Module Qzce8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qz8f2.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->installed_key_address st.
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_key_address _ _ _ (path_mapped _ _ _ _ M E) (installed_initializer_arenas input ctxt s0 k D _ E) Run).
Qed.
Import Qzce6 Qzce7 Qzccc Qz8f3.
Theorem initialized_target_before_fresh_heap input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
has_word sys(strlit "target")key ->heap_ptr_at sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_storage_key_table input ctxt s0 k st D Visit)as(buf & Key & bs & tab & Bs & _ & _ & Gap & Fit & _).
destruct(initialized_system_target_before_block input ctxt s0 k sys key D Root Target)as(b & B & Older).
destruct(system_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(h & base & H & Low & Stable).
pose proof(Stable _ _ (reached_root _ _))as Sk.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Safe & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as <-.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From)),Bs in B;injection B as <-.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End Qzce8.

Module Qzce9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qzc00 Qz8c3.
Theorem second_mark_live_table {F}(s t:state 64 F) owner tab hp key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->leaf_table_slot s owner 8 tab ->
88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
live_heap_table s hp tab 20 24 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\leaf_table_slot t owner 8 tab /\live_heap_table t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) Bs Slot Key Run)as(en & fin & v & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(He:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Hp).
change(live_heap_table(state_frame s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,ready_routed_table en tab ks ns ord 20 24 cap pos next ->resident_table_query tab hp ks ns ord cap 24 key 20).
{ apply(older_block_key en hp tab key Older ltac:(lia)). }
destruct(insert_live_heap_table en fin tab hp key (Word(n2w 1)) v 20 24 3 Live He Ah Hi Base ltac:(unfold table_key_width;lia) eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(run_keeps_key (strlit "ts") setter_member (proj1(block_read_keys _ (or_introl eq_refl))) (mark_read_call 8 "addr",s)(proj1 M) eq_refl _ _ Run);exact Bs.
- split;[|change(live_heap_table(state_frame t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell in *;rewrite <-Cell;change(memory(state_frame t)(owner+n2w 8)%w=memory(state_frame s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin tab ks ns ord pos 20 24 (2*half) next hp key (n2w 1) v owner 72 Me He ltac:(lia) Hi ltac:(lia) T K V _ Lo ltac:(lia) ltac:(lia) _ Body _ _).
+ right;split;[unfold table_key_width;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold table_outside_segment,segment_apart;repeat split;lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qzce9.

Module Qzcea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz44f Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00 Qzc01.
Import Qzc02 Qzc04.
Import Qzc05.
Definition protected_system_regions (prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=
prior b n \/block_middle owner hp b n.
Lemma protect_fresh_transaction {F}(s:state 64 F)owner hp bs tab prior:
owned_block_read_layout s owner bs tab prior ->
owned_block_read_layout s owner bs tab (protected_system_regions prior owner hp).
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n [P|(_ & _ & Above & _)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
+ left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n [P|(_ & _ & Above & _)];[exact(Sep b n P)|].
pose proof Lay as((_ & NE & _) & _ & KE & _);unfold table_outside_segment;repeat split;right;lia.
+ right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n [P|(_ & _ & Above & _)];[exact(Sep b n P)|].
pose proof Ready as((Lay & _) & _);pose proof Lay as((_ & NE & _) & _ & KE & _);unfold table_outside_segment;repeat split;right;lia.
Qed.
End Qzcea.

Module Qzceb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Lemma empty_mark_byte_frame {F}(s t:state 64 F) row name owner tab stop key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->stored_record_table s owner tab stop row ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row) name,s)=(None,t) ->
unchanged_around_bytes s t (w2n tab) (w2n stop-w2n tab).
Proof.
intros M G (Slot & Fit & Empty) Key Run.
destruct(returning_mark_read s t _ _ owner tab key (proj1 M) G Slot Key Run)as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)stop tab (record_key_size row)(record_stride row)no_segments)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
intros a Where;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
refine(empty_setter_outside en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half) _ rv Me T V Zero Head ltac:(change(1<=2*half);lia) ltac:(change(0<2*half);lia) Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma owned_block_same_data {F}(s t:state 64 F)hp bs bt owns buf:
owned_block_read_layout s hp bs bt owns ->owns buf 64 ->memory_globals t=memory_globals s ->
memaddrs t=memaddrs s ->be t=be s ->owned_block_read_layout t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(owned_block_read_write s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem owned_block_code_lookup_at {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
owned_block_read_layout s limit bs bt owns ->owns buf 64 ->owns tab (w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(owned_block_same_data s t limit bs bt owns buf Layout OwnBuf Data Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_block_same_data s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(owned_block_storage_key entry z limit bs bt owns buf (ValWord key) Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia) Make)as Lz;
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0048.Qza9f.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
change(owned_block_read_layout u limit bs bt owns)in Lz.
assert(Fr:=empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm & _ & Bm & _).
assert(Lm:owned_block_read_layout mid limit bs bt owns)by(apply(owned_block_read_write u mid limit bs bt owns tab (w2n stop-w2n tab) Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
apply(owned_block_same_data mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem owned_block_code_lookup {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
owned_block_read_layout s hp bs bt owns ->owns buf 64 ->owns tab (w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
owned_block_read_layout t hp bs bt owns.
Proof. exact(owned_block_code_lookup_at s t hp owner tab stop buf ret bs bt owns hp). Qed.
End Qzceb.

Module Qzcec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Theorem address_row_after_get_code {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
separated_address_row s owner addr limit tab stop ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
separated_address_row t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply(separated_address_frame s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:separated_address_row en owner addr limit tab stop)by(apply(separated_address_frame s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(code_row_same_data _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(code_row_through_storage_key entry z owner tab stop buf (ValWord key) Me Re Sk Floor Gap Make)as Rz;
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt owner);lia) Make)as(Gz & Around);
assert(Lz:separated_address_row z owner addr limit tab stop)by(apply(separated_address_frame entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Hu:heap_ptr_at u hp)by(change(heap_ptr_at z hp);unfold heap_ptr_at;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:has_word u(strlit "k")key)by(unfold u;apply bind_same).
change(code_row_at u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0048.Qza9f.confined_first_mark u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap (conj Stop Hi) ltac:(change(48<=72);lia) Row Key Write)as(Gm & Slot & Live).
change(separated_address_row u owner addr limit tab stop)in Lz.
assert(Fr:=empty_mark_byte_frame u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm & _ & Bm & _).
assert(Lm:separated_address_row mid owner addr limit tab stop).
{ apply(separated_address_frame u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:observed_code_row mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) End)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
apply(separated_address_frame mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End Qzcec.

Module Qzced.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzab4 Qzaa6 Qz479 Qz81 Qze1 Qz18 Qz5 Qz3 Qz1e.
Definition fixed_buffer f:=bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "key_to_nibbles").
Definition heap_query f:=account_writer f &&negb(fixed_buffer f).
Import Qz17a Qz31e Qz2ac Qz17b Qz4a2 Qz382 Qz1 Qz173 Qz479 Qz55.
End Qzced.

Module Qzcee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz616 Qz56 Qz4f5 Qz8dd Qzab4 Qz17a Qz60c Qz479 Qz31e Qze1 Qz55 Qz17b Qz17c Qz61c.
Definition witness_writer f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition witness_buffer f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:invariant_check pure_statement(call_frame_check witness_writer witness_buffer 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition ws_names:=Eval vm_compute in grow_preparation 14 [strlit "ws_get_account_optional"].
Definition ws_member f:=existsb(fun g=>bool_decide(f=g))ws_names.
Example witness_ts_check:forallb(Qz17c.entry_ok(strlit "ts")ws_member)(functions guestAst)=true /\keeps_key(strlit "ts")ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition witness_word_sites {F}(s:state 64 F)(a:word 64):=
(forall p f args,witness_writer f=true ->calls_here p f args ->
preserves_invocation after_block_read s (tracked_word a(memory s a))p f args) /\
(forall p st f args b ls rt,reached after_block_read s p st ->calls_here p f args ->witness_buffer f=true ->
Qz81.entry_call st f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock st))a).
Lemma witness_word_kept {F}(s t:state 64 F)a rv:code s=guest_table ->witness_word_sites s a ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C (Sem & Spatial) Run.
assert(P:preserves_phrase after_block_read s (tracked_word a(memory s a))after_block_read).
{ apply(invariant_check_sound after_block_read s (tracked_word a(memory s a)) (tracked_word_frame a (memory s a)) pure_statement (call_frame_check witness_writer witness_buffer 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(tracked_word_frame a (memory s a) u z);[|exact In].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) q Pure u z o (path_code _ _ C _ _ Site) E).
- intros p f args Good Here;exact(checked_call_frame witness_writer witness_buffer 16 after_block_read s a C (memory s a) Sem Spatial 16 p f args Good Here). }
exact(P s _ t (reached_root _ _) eq_refl Run I).
Qed.
Theorem code_row_through_witness {F}(s t:state 64 F)owner tab stop rv:
mapped s ->code_row_at s owner tab stop ->
(forall a,(a=(owner+n2w 40)%w \/exists off,off<=80 /\a=(tab+n2w off)%w) ->witness_word_sites s a) ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->code_row_at t owner tab stop.
Proof.
intros M (Ts & (D & Handle) & Fit & Empty) Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(run_keeps_key (strlit "ts") ws_member (proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check) _ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t (owner+n2w 40)%w=panSem.Word tab);rewrite(witness_word_kept s t _ rv (proj1 M)(Sites _ (or_introl eq_refl)) Run);exact Handle]|split;[exact Fit|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Bound;exact(witness_word_kept s t _ rv (proj1 M)(Sites _ (or_intror(ex_intro _ off(conj Bound eq_refl)))) Run).
Qed.
End Qzcee.

Module Qzcef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz32b Qz32a Qz31f Qz318 Qz382 Qzab2 Qzbcc Qz5f9 Qz67 Qz159 Qz4f Qz1 Qz3ad Qz330 Qz876 Qz5ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition packet_alloc_bind name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End Qzcef.

Module Qzcf0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz81 Qz17b Qz17a Qz378 Qz318 Qz61c Qz627 Qze1 Qz629 Qz6fe Qz64e Qzaa7.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz649 Qz31f Qz873 Qz874 Qz31e Qz1.
Import Qz898 Qz647 Qz64a Qz62d Qz709 Qz159 Qz4f Qz18 Qz2ac Qz4a.
Local Abbreviation deploy := (function_body guestFn_account_deployable).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition deploy_fields args:=matches_table transaction_reads args || matches_table block_reads args.
Definition foreign_deploy_set(p:prog 64):=match p with
|Call _ f args | DecCall _ _ f args _ =>named_setter f && negb(deploy_fields args)
|_=>false end.
Definition deploy_family:=Eval vm_compute in grow_preparation 14 [strlit "account_deployable"].
Definition deploy_member f:=existsb(fun g=>bool_decide(f=g))deploy_family.
Example deploy_set_sites_checked:
forallb(excluded_entry foreign_deploy_set deploy_member)(functions guestAst)=true /\
excludes_site foreign_deploy_set deploy_member deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzcf0.

Module Qzcf1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz459 Qzbcc Qzcef Qz897 Qz5f7 Qz5d5 Qz330 Qz382 Qz3ad Qz63.



Example decoder_call_writers:forallb(excluded_entry decode_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(excluded_entry decode_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(excluded_entry decode_site Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qzcf1.

Module Qzcf2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz3 Qz5 Qze3 Qz81 Qz48d Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz48e.
Import Qz48f Qz491 Qz467 Qz499.
Lemma avoids_caught_call {F} f args dst catch key h:
(catch=strlit "EvmErr" \/@callee_avoids F f) ->@avoids_evm_error F h ->
@avoids_evm_error F (panLang.Call(Some(dst,Some(catch,(key,h))))f args).
Proof.
intros Allowed Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk name]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- destruct(bool_decide(tag=catch)) eqn:Tag in E.
+ destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exact(Safe (set_var key exn(set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
+ injection E as -> -> _;destruct Allowed as[->|Fn];[discriminate Tag|rewrite C in L;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B)].
Qed.
Fixpoint caught_error_free (allow:mlstring->bool)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>caught_error_free allow a && caught_error_free allow b
|Dec _ _ _ b|While _ b=>caught_error_free allow b
|DecCall _ _ f _ b=>allow f && caught_error_free allow b
|panLang.Call(Some(_,Some(tag,(_,h)))) f _=>(bool_decide(tag=strlit "EvmErr") || allow f) && caught_error_free allow h
|_=>evm_error_free allow p end.
Lemma caught_error_free_sound {F} allow:(forall f,allow f=true ->@callee_avoids F f) ->
forall p,caught_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env;fix IH 1;intro p;destruct p;intro Q;try solve[exact(evm_error_free_sound allow Env _ Q)].
all:cbn [caught_error_free] in Q.
all:try solve[apply avoids_dec,IH,Q|apply avoids_loop,IH,Q].
all:try solve[apply andb_true_iff in Q as[A B];apply avoids_seq;apply IH;assumption|apply andb_true_iff in Q as[A B];apply avoids_branch;apply IH;assumption|apply andb_true_iff in Q as[A B];apply avoids_bound;[apply Env,A|apply IH,B]].
destruct o as[[dst [[tag[key h]]|]]|];try solve[apply(evm_error_free_sound allow Env);exact Q].
apply andb_true_iff in Q as[Either Body];apply avoids_caught_call.
- apply orb_true_iff in Either as[T|A];[left;exact(proj1(bool_decide_spec _) T)|right;exact(Env _ A)].
- exact(IH h Body).
Qed.
Fixpoint safe_caught_callee (fuel:nat)(name:mlstring):bool:=match fuel with O=>false|S k=>match FLOOKUP guest_table name with Some(_,(p,_))=>caught_error_free(safe_caught_callee k)p|None=>false end end.
Lemma safe_caught_callee_sound {F} k f:safe_caught_callee k f=true ->@callee_avoids F f.
Proof.
revert f;induction k as[|k IH];intros f Q;[discriminate Q|].
cbn [safe_caught_callee] in Q;intros vs p ls rt L;unfold lookup_code in L;destruct(FLOOKUP guest_table f) as[[ps[b sh]]|] eqn:Fn;[|discriminate Q].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L];exact(caught_error_free_sound _ (fun f=>IH f) b Q).
Qed.
End Qzcf2.

Module Qzcf3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz378 Qz90 Qzab Qz8f Qz8e Qz374 Qz9f Qz74 Qz473 Qz491 Qz48f Qz48e Qzcf2 Qz479 Qz63.
Definition decoder_rlp_names:=List.map strlit ["rlp_decode_fully";"rlp_item";"rlp_list_to_slices"].
Example decoder_rlp_errors:forallb(safe_caught_callee 15)decoder_rlp_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_rlp_result {F}(s t:state 64 F) f args b ls sh r hp fp sp:
List.In f decoder_rlp_names ->mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qz81.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\unchanged_above s t(w2n sp).
Proof.
intros In M Ptr Ord (vs & Args & L & Tick) Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(safe_caught_callee_sound 15 _ ((proj1(forallb_forall _ _))decoder_rlp_errors _ In) _ _ _ _ L en t ex (proj1 M) Run). }
assert(F0:Qz90.framed en en hp fp sp) by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(full_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & _ & Hi);exists hp;auto.
- destruct(item_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & _ & Hi);exists hp;auto.
- assert(Fn:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh))) by(rewrite(proj1 M);exact L).
pose proof(Qz173.mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Ls)as ->.
destruct(bounded_slices_frame en t hp fp sp v M Ptr Ord Run)as(count & _ & _ & _ & P & O & _ & Hi);eexists;exact(conj P(conj O Hi)).
Qed.
End Qzcf3.

Module Qzcf4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbcd Qz622.
Import Qzbce Qzcf3 Qz90 Qzcf2 Qz48f Qz491 Qz48e Qz473 Qz477 Qz378 Qz63 Qz9a Qz479.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Lemma fail_has_no_flow {F}(s t:state 64 F) args r:code s=guest_table ->
evaluate(Call(Some(None,None))(strlit "mpt_fail")args,s)=(r,t) ->launch_flow r ->False.
Proof.
intros C E Flow;destruct r as[[| | | |v|tag ex|evt]|];try contradiction;
try solve[exact(mpt_fail_cannot_finish _ _ _ _ C E Logic.I)].
change(tag=strlit "EvmErr")in Flow;subst tag.
exact(avoids_plain_call _ args None (safe_caught_callee_sound 4 _ mpt_fail_safe) s t ex C E).
Qed.
Lemma caught_item_result {F}(s t:state 64 F) hp fp sp r:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(caught_item,s)=(r,t) ->launch_flow r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\Qz8e.unchanged_above s t(w2n sp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b [ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
exact(decoder_rlp_result s z _ _ b ls sh _ hp fp sp (or_introl eq_refl) M Ptr Ord
(ex_intro _ vs (conj A(conj L Zero))) Body Logic.I).
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply fail_has_no_flow;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(safe_caught_callee_sound 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _ (or_introl eq_refl)) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Body).
Qed.
End Qzcf4.

Module Qzcf5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbce Qzbcd Qz622.
Import Qzcf3 Qzcf4 Qzbcf Qz60c Qz56 Qz2ac Qzab4 Qz473 Qz479 Qz477 Qz170 Qz616 Qz4f5 Qz55 Qz63.
Import panLang.
Definition field_offsets:list N:=[0;40;48].
Definition decoder_store_class(a e:exp 64):=
existsb(fun i=>bool_decide(a=account_field i))field_offsets ||
(bool_decide(a=Var Local(strlit "lp")) && scalar_rhs e).
Definition decoder_leaf(p:prog 64):=pure_statement p ||match p with
|Store a e=>decoder_store_class a e
|Call(Some(None,None)) f _=>bool_decide(f=strlit "mpt_fail") ||bool_decide(p=clear_balance)
|Call(Some(_,Some _)) _ _=>bool_decide(p=caught_item)
|_=>false end.
Definition decoder_rlp f:=existsb(fun g=>bool_decide(f=g))decoder_rlp_names.
Example decoder_plan:invariant_check decoder_leaf decoder_rlp decoder_body=true.
Proof.
vm_compute;repeat match goal with |-context[excluded_middle_informative ?P] =>
destruct(excluded_middle_informative P);try congruence end;reflexivity.
Qed.


Definition decoder_record_sites {F}(en:state 64 F):=
(forall i e u v,List.In i field_offsets ->reached decoder_body en(Store(account_field i)e)u ->
eval u e=Some v ->exists w,v=ValWord w) /\
(forall e u dst,reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart).
Lemma field_fits i:List.In i field_offsets ->i+8<=56.
Proof. intros[<-|[<-|[<-|[]]]];lia. Qed.
Import Qz3bc Qz8e.
Definition decoder_entry_room {F}(u:state 64 F)(addr:word 64):=
exists hp fp sp, arena_pointers u hp fp sp /\ ordered_arenas hp fp sp /\ w2n sp<=w2n addr.
Lemma decoder_room_globals {F}(u z:state 64 F) addr: globals z=globals u ->
decoder_entry_room u addr ->decoder_entry_room z addr.
Proof.
intros G (hp & fp & sp & Ptr & Ord & Hi);exists hp,fp,sp;split;[|auto].
unfold arena_pointers in *;rewrite G;exact Ptr.
Qed.


Theorem decoder_entry_frame {F}(start s t:state 64 F) p args b ls rt r addr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")args ->Qz81.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
let en:=set_locals ls(dec_clock s) in scratchStart<=w2n addr ->
decoder_entry_room en addr ->decoder_record_sites en ->
evaluate(b,en)=(r,t) ->finish_or_error r -> memory t addr=memory s addr.
Proof.
intros M Base At Here Enter en Floor Arenas (Fields & Lane) Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>decoder_entry_room u addr /\ tracked_word addr(memory s addr)u).
assert(Same:forall u z,memory_globals z=memory_globals u ->P u ->P z).
{ intros u z E (Room & Cell);split.
- exact(decoder_room_globals u z addr (f_equal snd E) Room).
- exact(tracked_word_frame addr(memory s addr) u z E Cell). }
assert(Caught:preserves_phrase decoder_body en P caught_item).
{ intros u o z Visit Prior E Good.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi) Cell].
destruct(caught_item_result u z hp fp sp o (path_mapped _ en _ _ Ms Visit) Ptr Ord E Good) as(next & Pz & Oz & Keep).
split;[exists next,fp,sp;auto|unfold tracked_word in *;rewrite(Keep addr Hi);exact Cell]. }
assert(Keep:preserves_phrase decoder_body en P decoder_body).
{ refine(invariant_check_sound decoder_body en P Same decoder_leaf decoder_rlp _ _ decoder_body decoder_plan).
- intros q Check;unfold decoder_leaf in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _ (arithmetic_read_only_sound _ (@no_reads_sound F) _ Pure _ _ _ (path_code _ en C _ _ Visit) E) Prior). }
destruct q;try discriminate Action.
+ intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold decoder_store_class in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i & In & Eq);apply bool_decide_spec in Eq;subst e.
destruct(Fields _ _ _ _ In Visit V)as(w & ->);exact(decoder_scalar_field_misses _ _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit(field_fits i In)Floor D).
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(scalar_rhs_value e0 u val Scalar V)as(w & ->);split;[|exact Logic.I];intro Eq;subst dst;pose proof(Lane _ _ _ Visit D);lia. }
unfold P,tracked_word in *;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as <- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as <- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(misses_words_sound _ _ _ _ _ _ (Sep dst val D V) Put);exact(proj2 Prior).
+ destruct o as[[[dst|][[tag [key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
* apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(fail_has_no_flow u z _ o (path_code _ en C _ _ Visit) E Good).
* apply bool_decide_spec in Clear;rewrite Clear.
refine(preserves_plain_call _ _ P Same None _ _ eq_refl _).
intros u body loc sh o z Visit Prior Call E _;pose proof(path_code _ en C _ _ Visit)as Cu.
pose proof(decoder_clear_writes _ _ _ _ _ _ _ _ _ _ _ _ M Base At Here Enter Visit Call Floor)as W.
split.
{ pose proof Call as(vs' & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu memzero_lookup_region L)as ->.
exact(decoder_room_globals u z addr (memzero_keeps_globals (set_locals loc(dec_clock u)) z o Cu E) (proj1 Prior)). }
unfold tracked_word;rewrite(run_memory_cell body (set_locals loc(dec_clock u)) addr Cu W (_,_) (reached_root _ _)
(Qz17b.checked_callee _ _ _ _ _ _ Cu Call) o z E);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold decoder_rlp in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi) Cell].
destruct(decoder_rlp_result u z f xs body loc sh o hp fp sp In (path_mapped _ en _ _ Ms Visit) Ptr Ord Call E Good) as(next & Pz & Oz & Keep).
split;[exists next,fp,sp;auto|unfold tracked_word in *;rewrite(Keep addr Hi);exact Cell]. }
assert(G:launch_flow r) by(destruct r as[[| | | |v|tag ex|evt]|];exact Flow ||contradiction).
exact(proj2(Keep en r t (reached_root _ _) (conj Arenas eq_refl) Run G)).
Qed.
End Qzcf5.

Module Qzcf6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz378 Qz90 Qzab Qz8f Qz8e Qz374 Qz9f Qz74 Qz473 Qz491 Qz48f Qz48e Qzcf2 Qz479 Qz63.
Import Qz19b Qz70 Qzcf3 Qzcf4 Qz477 Qzbce Qz9a.
Theorem decoder_rlp_low_region {F}(s t:state 64 F) f args b ls sh r hp fp sp:
List.In f decoder_rlp_names ->mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
Qz81.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\ unchanged_below s t(w2n hp).
Proof.
intros In M Ptr Ord (vs & Args & L & Tick) Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(safe_caught_callee_sound 15 _ ((proj1(forallb_forall _ _))decoder_rlp_errors _ In) _ _ _ _ L en t ex (proj1 M) Run). }
assert(F0:Qz90.framed en en hp fp sp) by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(full_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & (Dom & Endian & Low) & Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold ordered_arenas in Ord;lia]].
- destruct(item_framed vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & (Dom & Endian & Low) & Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold ordered_arenas in Ord;lia]].
- assert(Fn:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh))) by(rewrite(proj1 M);exact L).
pose proof(Qz173.mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Ls)as ->.
destruct(bounded_slices_frame en t hp fp sp v M Ptr Ord Run)as(count & _ & _ & Inc & P & O & Low & Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma caught_item_low_region {F}(s t:state 64 F) hp fp sp r:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(caught_item,s)=(r,t) ->launch_flow r ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\ unchanged_below s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b [ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
exact(decoder_rlp_low_region s z _ _ b ls sh _ hp fp sp (or_introl eq_refl) M Ptr Ord
(ex_intro _ vs (conj A(conj L Zero))) Body Logic.I).
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply fail_has_no_flow;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(safe_caught_callee_sound 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _ (or_introl eq_refl)) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Body).
Qed.
End Qzcf6.

Module Qzcf7.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzab0 Qzab1.
Lemma separated_fee_writes {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall i,List.In i [64;72;184;192] -> addr<>(ev+n2w i)%w) ->fee_entry f=true ->
Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Away Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(excluded_body foreign_fee_store fee_member fee_store_table s f args b ls rt C Enter Member) as Region.
assert(NoChange:keeps_key(strlit "ev")leaves_active b=true).
{ apply(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ C Enter).
unfold fee_entry in Fee;apply Bool.orb_true_iff in Fee as[F1|F2];[apply bool_decide_spec in F1;subst f|apply bool_decide_spec in F2;subst f];vm_compute;reflexivity. }
set(en:=set_locals ls(dec_clock s)) in *;split.
- intros a e q dst v At D V;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Check.
change(negb(fee_store_ok a e)=false) in Check;apply Bool.negb_false_iff in Check.
destruct(actual_fee_store a e Check) as(i & I & -> & Sc);destruct(scalar_rhs_value _ _ _ Sc V) as(w & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C NoChange At)) as G.
rewrite(gas_address_eval q _ ev i (eq_trans G Ev)) in D;injection D as <-;split;[|exact Logic.I].
exact(Away i I).
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.

Definition delegation_data f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_new";"htab_set";"recover_authority";"set_code";"increment_nonce";"decode_account_from_leaf";"keccak256";"key_to_nibbles"]).
Definition delegation_cut f:= fee_entry f||bool_decide(f=strlit "acct_new")||bool_decide(f=strlit "sk_make")||delegation_data f.
Definition delegation_calls p f:=if bool_decide(f=strlit "memcpy") then copy_mark p else bounded_writers delegation_cut 12 f.
Example delegation_cut_checked:site_writer_check(fun _ _=>false)header_byte delegation_calls deleg_body=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_keeps_active:keeps_key(strlit "ev")leaves_active deleg_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_data_footprint input ctxt s0 k en ev addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deleg_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n addr ->(forall i,List.In i [64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall site s f args b ls rt,reached deleg_body en site s ->calls_here site f args ->
delegation_data f=true ->Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr) ->
table_writes_separate deleg_body en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(declaration_base _ _ _ D).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(site_writer_footprint(fun _ _=>false)header_byte delegation_calls deleg_body en addr delegation_cut_checked).
- intros site s f args b ls rt At Here Good Enter;unfold delegation_calls in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+ apply bool_decide_spec in Eq;subst f;exact(reached_code_copy start s site args b ls rt addr M Base Floor (reached_trans _ _ _ _ _ _ Root At) Good Here Enter).
+ refine(bounded_writers_sound delegation_cut deleg_body en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Entry.
pose proof(reached_trans _ _ _ _ _ _ Root Visit) as All.
unfold delegation_cut in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
* pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ C delegation_keeps_active Visit))as G.
exact(separated_fee_writes u g xs q loc sh ev addr (path_code _ _ C _ _ Visit) (eq_trans G Ev) Away Fee Entry).
* apply bool_decide_spec in Acct;subst g.
assert(G:global_word start(strlit "empty_trie_root")).
{ change(global_word s0(strlit "empty_trie_root"));eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(account_constructor_writes start u p xs q loc sh addr M Base G All Call Entry Floor).
* apply bool_decide_spec in Sk;subst g.
destruct(reached_storage_key_range start M Base (initialized_sk_range _ _ D) p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(path_code _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(storage_key_reached_writes (set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
* exact(Data _ _ _ _ _ _ _ Visit Call Other Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(reached_header_address start st a e dst addr M Base Floor
(reached_trans _ _ _ _ _ _ Root Visit) Mark Dest).
Qed.
End Qzcf7.

Module Qzcf8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qzaa8 Qz622 Qz3de Qz173 Qz4e8 Qze3 Qz870.
Import list.
Import extra.
Import Qz4f9 Qz620 Qz61b Qz61f Qz86f.
Definition table_fields:=match function_body guestFn_htab_new with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition header_key:=strlit "t".
Definition table_header_mark(p:prog 64):=match p with Store (Op Add [Var Local k;Const off]) _=>bool_decide(k=header_key)&&(w2n off<=?80)|_=>false end.
Definition table_field_env:lexical_env:=(FEMPTY |+ (strlit "key_len",One)) |+ (strlit "cap",One).
Example table_field_checks:
forallb(excluded_entry table_header_mark dispatch_reader)(functions guestAst)=true /\
scoped_slot header_key table_header_mark dispatch_reader table_fields=true /\
scalar_store_scope table_header_mark dispatch_reader table_field_env table_fields=true /\
direct_writer_check(fun a e=>table_header_mark(Store a e))(fun _ _=>false)dispatch_reader table_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_offset a e:table_header_mark(Store a e)=true ->exists i,w2n i<=80 /\a=increment header_key i.
Proof. intro Q;unfold table_header_mark in Q;solve_mark_match Q;apply andb_true_iff in Q as(K & B);apply bool_decide_spec in K;subst;apply N.leb_le in B;eauto. Qed.
Lemma table_field_writes {F}(s:state 64 F)t addr:
code s=guest_table ->has_word s header_key t ->lexical_state table_field_env s ->w2n t+88<=w2n addr ->
table_writes_separate table_fields s addr.
Proof.
intros C Ptr Lex End;destruct table_field_checks as(Closed & Scope & Shapes & Direct).
apply(direct_writer_footprint _ _ _ _ _ _ Direct).
- intros p u f xs b ls rt At Here Read Enter.
pose proof(path_code _ _ C _ _ At) as Cu.
pose proof(excluded_body any_store dispatch_reader dispatch_readers_closed u f xs b ls rt Cu Enter Read) as Z.
split;intros a e st dst;[intros v Visit|intro Visit];pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed _ (set_locals ls(dec_clock u)) _ st Cu Z Visit) as Bad;discriminate Bad.
- intros a e u dst v At Mark D V.
destruct(scoped_stores_scalar _ _ Closed _ _ Shapes s u a e C Lex At Mark v V)as(w & ->).
pose proof(scoped_slot_sound header_key _ _ Closed table_fields Scope s u _ C At Mark)as Same.
destruct(field_offset _ _ Mark)as(i & B & ->);rewrite(increment_eval u _ t _ (eq_trans Same Ptr))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n i),frame_slot_offset in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a e st dst At Bad;discriminate Bad.
Qed.
Definition table_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=header_key)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 88)|_=>false end.
Example table_alloc_sources:forallb(excluded_entry table_alloc_mark writer_family)(functions guestAst)=true /\forallb(excluded_entry table_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition table_params:=[(strlit "key_len",One);(strlit "cap",One)].
Example table_decl:FLOOKUP guest_table(strlit "htab_new")=Some(table_params,(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma table_inputs {F}(s:state 64 F)args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->exists (l c:panSem.v 64), FLOOKUP ls(strlit "key_len")=Some l /\ FLOOKUP ls(strlit "cap")=Some c /\shape_of l=One /\shape_of c=One.
Proof.
intros C L;unfold lookup_code in L;rewrite C,table_decl in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
cbv [table_params] in Shapes;repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
do 2 eexists;repeat split;reflexivity || symmetry;assumption.
Qed.
Lemma table_input_shapes {F}(s:state 64 F)args ls rt p:code s=guest_table ->
lookup_code(code s)(strlit "htab_new")args=Some(p,(ls,rt)) ->lexical_state table_field_env (set_locals ls s).
Proof.
intros C L;destruct(table_inputs s args ls rt p C L) as(l & c & Len & Cap & Sl & Sc).
intros key sh;unfold table_field_env;rewrite !FLOOKUP_UPDATE;
destruct(decide(key=strlit "cap"))as[->|N];[|destruct(decide(key=strlit "key_len"))as[->|N2]];intro E.
- injection E as <-;unfold slot_shape;change(option_map (@shape_of 64) (FLOOKUP ls(strlit "cap"))=Some One);rewrite Cap;cbn;congruence.
- injection E as <-;unfold slot_shape;change(option_map (@shape_of 64) (FLOOKUP ls(strlit "key_len"))=Some One);rewrite Len;cbn;congruence.
- rewrite FLOOKUP_EMPTY in E;repeat match type of E with context[if ?x then _ else _]=>destruct x end;congruence.
Qed.
Local Opaque table_fields function_body guest_table evaluate.
Theorem heap_table_constructor_writes {F}(start s:state 64 F) site args p ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start site s ->calls_here site(strlit "htab_new")args ->
Qz81.entry_call s(strlit "htab_new")args p ls rt ->scratchStart<=w2n addr ->
table_writes_separate p(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At Here Enter Floor;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof Enter as(vs & A & L & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C table_decl L) as ->.
pose proof(table_input_shapes _ _ _ _ _ C L) as Lex.
set(en:=set_locals ls(dec_clock s));assert(Site:reached Qz1e.entry_call start(function_body guestFn_htab_new)en).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
destruct(source_selected_heap table_alloc_mark (proj1 table_alloc_sources)(proj2 table_alloc_sources) eq_refl eq_refl eq_refl start en (function_body guestFn_htab_new) M Base eq_refl Site)as(hp & Hp & Lo & Hi & Align).
apply writes_safe_separate;intros q t Path.
assert(Form:function_body guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[Const(n2w 88)]table_fields) by reflexivity.
rewrite Form in Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(b & u & Edge & More)];[exact Logic.I|].
inversion Edge;subst;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(av & AA & LL & _);injection AA as <- end.
all:unfold lookup_code in LL;rewrite C in LL || change(code en) with (code s) in LL;try rewrite C in LL;rewrite alloc_lookup_fields in LL;destruct(_ && _)%bool in LL;[injection LL as <- LL1 LL2;subst|discriminate LL].
- lazymatch type of More with reached _ ?st _ _=>pose proof(excluded_reach any_store dispatch_reader dispatch_readers_closed (function_body guestFn_alloc) st q t C ltac:(vm_compute;reflexivity) More) as Bad end.
destruct q;try exact Logic.I;discriminate Bad.
-
lazymatch goal with E:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>pose proof(heap_alloc_return st z (n2w 88) v C eq_refl E) as(ptr & Old & Room & End & Ret & _) end.
subst val.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Hi);change(w2n(n2w 88:word 64)) with 88 in Room;change(w2n heap_limit) with scratchStart in End.
lazymatch type of More with reached _ ?st _ _=>assert(Fields:table_writes_separate table_fields st addr) end.
{ lazymatch goal with |-table_writes_separate _ ?st _=>apply(table_field_writes st hp addr) end;
[exact(child_code _ en _ _ C Edge)|reflexivity| |lia].
intros key sh Known;assert(Ne:key<>strlit "t") by(intro Eq;subst key;discriminate Known).
unfold slot_shape;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key sh Known). }
destruct Fields as(W & B);destruct q;try exact Logic.I;
[intros dst v;exact(W _ _ _ dst v More)|intro dst;exact(B _ _ _ dst More)].
Qed.
End Qzcf8.

Module Qzcf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453 Qz41a.
Import Qz609 Qz621 Qz623 Qz32b Qz32a Qz67.
Import panLang.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import SourceSemantics.
Import Qzaac Qzab0 Qzaad.
Example delegation_key_arguments:forallb(excluded_entry invalid_key_copy nested_prepare)(functions guestAst)=true /\
excludes_site invalid_key_copy nested_prepare deleg_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma delegation_key_args {F}(en s:state 64 F) p args:
code en=guest_table ->reached deleg_body en p s ->calls_here p(strlit "key_to_nibbles")args ->args=trie_key_args.
Proof.
intros C At Here;pose proof(excluded_reach invalid_key_copy nested_prepare (proj1 delegation_key_arguments)
_ _ _ _ C (proj2 delegation_key_arguments) At) as Good.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];cbn [invalid_key_copy] in Good.
all:change(negb(match args with [Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=nibble_buffer)|_=>false end)=false) in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Import Qz23.
Local Opaque guestAst.
Theorem delegation_nibble_writes input ctxt s0 k en site s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start deleg_body en ->
reached deleg_body en site s ->calls_here site(strlit "key_to_nibbles")args ->
Qz81.entry_call s(strlit "key_to_nibbles")args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root At Here (vs & A & L & Tick) Floor.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);exact(evaluate_decls_functions _ guestAst s0 D).
- exact(declaration_domain guestAst _ s0 D). }
destruct nibble_global_sources as(Only & Observe & Callees);pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(delegation_key_args en s site args (path_code _ _ (proj1 M) _ _ Root) At Here)as ->.
assert(Small:64<=scratchStart) by(change(64<=2952790016);lia).
pose proof(initialized_buffer_range nibble_buffer 64 Small eq_refl _ _ D) as Init.
destruct(reached_buffer_range nibble_buffer 64 Small Only Observe Callees start M (declaration_base _ _ _ D) Init site s All) as(buf & Buf & End).
cbn [trie_key_args extra.OPT_MMAP eval] in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ All),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(nibble_reached_writes _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
End Qzcf9.

Module Qzcfa.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Definition hash_frame_callee f:=bool_decide(f=strlit "keccak256").
Definition semantic_query f:=hash_frame_callee f ||bool_decide(f=strlit "decode_account_from_leaf").
End Qzcfa.

Module Qzcfb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Import Qz3a0 Qz1 Qzef.
Open Scope N_scope.
Import Qz61f.
Import Qzbce Qzbcc Qz61c Qz19b.
Import words.
Import panProps.
Open Scope N_scope.
Definition local_field_site(p:prog 64):=match p with
|Store a (Var Global _)=>false
|Store a e=>account_output_site p
|_=>false end.
Definition local_field_scalar known e:=typed_scalar known e ||match e with
|RField i(Var Local k)=>bool_decide(i=1) &&match FLOOKUP known k with Some(Comb[One;One;One;One])=>true|_=>false end
|_=>false end.
Lemma local_field_scalar_sound {F} known e(s:state 64 F)v:lexical_state known s ->
local_field_scalar known e=true ->eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env Q V;unfold local_field_scalar in Q;apply orb_true_iff in Q as[Scalar|Field];[exact(typed_scalar_sound _ _ _ _ Env Scalar V)|].
destruct e;try discriminate Field;destruct e;try discriminate Field;destruct v0;try discriminate Field.
apply andb_true_iff in Field as[Index Kind];apply bool_decide_spec in Index;subst n.
destruct(FLOOKUP known m)as[sh|]eqn:T;try discriminate Kind.
destruct sh as[|xs|];try discriminate Kind;do 4 (destruct xs as[|a xs];[discriminate Kind|destruct a;try discriminate Kind]);destruct xs;try discriminate Kind.
specialize(Env _ _ T);unfold slot_shape in Env;destruct(FLOOKUP(locals s)m)as[w|]eqn:At;try discriminate.
injection Env as Shape;destruct w as[w|xs|nm fs];try discriminate Shape.
destruct xs as[|a [|b [|c [|d [|h tl]]]]];try discriminate Shape.
cbn[shape_of list.MAP]in Shape;injection Shape as A B C D.
cbn[eval]in V;rewrite At in V;injection V as <-;apply shaped_one,B.
Qed.
Section Fields.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Fixpoint local_field_scope (known:lexical_env)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && local_field_scope known a && local_field_scope known b
|If _ a b=>local_field_scope known a && local_field_scope known b
|Dec k sh _ b=>local_field_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && local_field_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || local_field_scalar known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate guest_table.
Theorem local_field_scope_sound {F} p:forall known,local_field_scope known p=true ->forall(s t:state 64 F) a e,
code s=guest_table ->lexical_state known s ->reached p s (Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Q At);congruence];
destruct(reach_first _ _ _ _ At) as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn [local_field_scope] in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply child_code;eassumption|apply (lexical_extend _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(local_field_scalar_sound _ _ _ _ Keys Q E).
- inversion Step.
- destruct Q as((Shape & L) & R);inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|eapply child_code;eassumption|eapply lexical_after;[exact Keys|exact Shape|eassumption|exact Logic.I]|exact More|exact W].
- destruct Q as(L & R);inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;
[eapply IHp1|eapply IHp2];eassumption.
- destruct Q as(Allowed & Ok);inversion Step;subst.
+ match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ (child_code _ _ _ _ C Step) Safe More);congruence.
+ eapply IHp;[exact Ok|eapply child_code;eassumption|eapply lexical_extend;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End Fields.

Example local_field_plan:forallb(excluded_entry local_field_site decode_child)(functions guestAst)=true /\
local_field_scope local_field_site decode_child FEMPTY account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_local_field_scalar {F}(en u:state 64 F)a e v:
code en=guest_table ->reached decoder_body en (Store a e)u ->
local_field_site(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C Visit Mark V;assert(Output:account_output_site(Store a e)=true).
{ unfold local_field_site in Mark;destruct e;try exact Mark;destruct v0;exact Mark || discriminate Mark. }
destruct(descend_output_decl _ _ _ _ _ _ _ Visit Output)as(it & A).
destruct(descend_output_decl _ _ _ _ _ _ _ A Output)as(err & B).
set(st:=set_var(strlit "e")err(set_var(strlit "it")it en))in *.
change(reached(Seq caught_item account_tail)st(Store a e)u)in B.
destruct(reach_first _ _ _ _ B)as[(Bad & _)|(p & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 decode_output_sites) _ st _ _ C caught_excludes_output More);congruence.
- eapply(local_field_scope_sound local_field_site decode_child (proj1 local_field_plan) account_tail FEMPTY (proj2 local_field_plan) z u a e).
+ eapply eq_trans;[eapply evaluate_code_invariant;eassumption|exact C].
+ intros k sh Bad;discriminate Bad.
+ exact More.
+ exact Mark.
+ exact V.
Qed.
End Qzcfb.

Module Qzcfc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbce Qzbcd Qz622.
Import Qzcfb Qzbcf Qz3de.
Import SourceSemantics.
Definition root_constants:=List.map strlit ["empty_trie_root";"empty_code_hash"].
Definition other_field_global(p:prog 64):=match p with Store a (Var Global k)=>
account_output_site p && negb(existsb(fun g=>bool_decide(k=g))root_constants)
|_=>false end.
Example decoder_field_globals:forallb(excluded_entry other_field_global decode_child)(functions guestAst)=true /\
excludes_site other_field_global decode_child decoder_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma field_source_cases a e:account_output_site(Store a e)=true ->
local_field_site(Store a e)=true \/exists key,e=Var Global key.
Proof. intros H;destruct e;try(left;exact H);destruct v;[left;exact H|right;eauto]. Qed.
Lemma installed_root_constants input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
forall key,List.In key root_constants ->global_word(set_clock k s0)key.
Proof.
intros D key In;change(global_word s0 key);eapply(install_word key guestAst _ s0 false);
[discriminate|exact D|destruct In as[<-|[<-|[]]];vm_compute;reflexivity].
Qed.
Theorem initialized_decoder_field_width {F}(start s u:state 64 F) p xs b ls rt off e val:
code start=guest_table ->(forall key,List.In key root_constants ->global_word start key) ->
reached Qz1e.entry_call start p s ->calls_here p(strlit "decode_account_from_leaf")xs ->
Qz81.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))(Store(account_field off)e)u ->
eval u e=Some val ->exists w,val=ValWord w.
Proof.
intros C Constants At Here Enter Visit Read;pose proof(path_code _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(field_source_cases (account_field off)e eq_refl)as[Local|(key & ->)].
- exact(reached_local_field_scalar en u _ _ _ Cs Visit Local Read).
- pose proof(excluded_reach _ _ (proj1 decoder_field_globals) decoder_body en _ _ Cs (proj2 decoder_field_globals) Visit)as K.
change(negb(existsb(fun g=>bool_decide(key=g))root_constants)=false)in K.
apply Bool.negb_false_iff,existsb_exists in K as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
assert(Body:reached Qz1e.entry_call start decoder_body en).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(reached_global_word _ _ _ _ key(reached_trans _ _ _ _ _ _ Body Visit)(Constants key In))as(w & W).
change(FLOOKUP(globals u)key=Some val)in Read;rewrite W in Read;injection Read as <-;eauto.
Qed.
End Qzcfc.

Module Qzcfd.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4 Qzab3 Qz378.
Import Qzbce.
Import Qzcfa Qzcf5 Qzcfc Qzbcf.
Definition decoder_lane_room {F}(en:state 64 F):=forall e u dst,
reached decoder_body en(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n dst<scratchStart.


Definition account_frames {F}(en:state 64 F)addr initial:=forall p f args,List.In f account_queries ->calls_here p f args ->
preserves_invocation dispatch_body en (tracked_word addr initial) p f args.
End Qzcfd.

Module Qzcfe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651 Qz61c Qz4f9 Qz2ea.
Import asm.
Import panLang.
Definition lane_store(p:prog 64):=match p with Store(Var Local k)_=>bool_decide(k=strlit "lp")|_=>false end.
Example no_nested_lane:forallb(excluded_entry lane_store decode_child)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint decoder_suffix n (p:prog 64):option(prog 64):=match n with
|O=>Some p|S k=>match p with Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>decoder_suffix k q|_=>None end end.
Fixpoint only_suffix n (p:prog 64):bool:=match n with
|O=>true|S k=>match p with Seq a q=>excludes_site lane_store decode_child a &&only_suffix k q
|Dec _ _ _ q=>only_suffix k q|DecCall _ _ f _ q=>decode_child f &&only_suffix k q|_=>false end end.
Lemma reached_decoder_suffix {F} n:forall p cut(s u:state 64 F) q,
decoder_suffix n p=Some cut ->only_suffix n p=true ->code s=guest_table ->
reached p s q u ->lane_store q=true ->exists z,reached p s cut z /\reached cut z q u.
Proof.
induction n;intros p cut s u q Cut Check C At Mark.
- injection Cut as <-;exists s;split;[constructor|exact At].
- destruct p;try discriminate Cut;cbn[decoder_suffix]in Cut;cbn[only_suffix]in Check;
destruct(reach_first _ _ _ _ At)as[(<- & _)|(a & en & Edge & More)];try discriminate Mark.
all:assert(Ce:code en=guest_table) by exact(child_code _ _ _ _ C Edge).
all:assert(First:reached _ s a en) by exact(reached_child _ _ _ _ _ _ (reached_root _ _) Edge).
all:inversion Edge;subst.
all:try apply andb_true_iff in Check as[L R].
all:try solve[pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ C L More);congruence].
all:try solve[match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ no_nested_lane _ _ _ _ _ _ C E L)as Off end;
pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ Ce Off More);congruence].
all:destruct(IHn _ _ _ _ _ Cut ltac:(assumption) Ce More Mark)as(z & Path & Last);
exists z;split;[exact(reached_trans _ _ _ _ _ _ First Path)|exact Last].
Qed.
Definition balance_length:exp 64:=RField 2(Var Local(strlit "f1")).
Definition balance_guard:prog 64:=If(Cmp Lower(Const(n2w 32))balance_length)
(Call(Some(None,None))(strlit "mpt_fail")[Const(n2w 22)])Skip.
Definition guard_header(p:prog 64):=match p with
|Seq (If(Cmp Lower(Const n)(RField _ (Var Local k))) _ _) _=>bool_decide(n=n2w 32)&&bool_decide(k=strlit "f1")
|_=>false end.
Definition guard_depth:=Eval vm_compute in List.find(fun n=>match decoder_suffix n decoder_body with
|Some p=>guard_header p|None=>false end)(List.seq 0 42).
Definition balance_prefix:=match guard_depth with Some n=>n|None=>O end.
Definition balance_region:=match decoder_suffix balance_prefix decoder_body with Some p=>p|_=>Skip end.
Definition after_balance_guard:=match balance_region with Seq _ tail=>tail|_=>Skip end.
Example guard_shape:decoder_suffix balance_prefix decoder_body=Some balance_region /\
only_suffix balance_prefix decoder_body=true /\balance_region=Seq balance_guard after_balance_guard /\
excludes_site lane_store decode_child balance_guard=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_region after_balance_guard balance_guard.
Theorem lane_passed_guard {F}(en u:state 64 F) q:
code en=guest_table ->reached decoder_body en q u ->lane_store q=true ->
exists st z,reached decoder_body en balance_region st /\evaluate(balance_guard,st)=(None,z) /\
reached after_balance_guard z q u.
Proof.
intros C At Mark;destruct guard_shape as(Cut & Check & Shape & Outside).
destruct(reached_decoder_suffix balance_prefix _ _ _ _ _ Cut Check C At Mark)as(st & Region & Within).
pose proof(path_code _ _ C _ _ Region)as Cs.
rewrite Shape in Within.
destruct(reach_first (Seq balance_guard after_balance_guard) st q u Within)as[(Eq & _)|(a & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst.
- pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ Cs Outside More);congruence.
- eexists; eexists;split;[exact Region|split;eassumption].
Qed.

Local Transparent balance_guard.
Local Opaque balance_length.
Lemma normal_balance_guard {F}(s z:state 64 F):code s=guest_table ->
evaluate(balance_guard,s)=(None,z) -> z=s /\ exists len,eval s balance_length=Some(ValWord len) /\w2n len<=32.
Proof.
intros C E;unfold balance_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(eval s balance_length)as[[[len]| | ]|]eqn:Len;try discriminate E.
cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 32:word 64))with 32 in E.
destruct(N.ltb_spec 32(w2n len))as[Big|Fit].
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C E Logic.I).
- rewrite evaluate_eqn in E;injection E as <-;split;[reflexivity|exists len;auto].
Qed.
End Qzcfe.

Module Qzcff.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5 Qz4f Qz67 Qz18 Qz81 Qz1e Qze3 Qz32a Qz608 Qzab1 Qz329 Qz318 Qz31d Qz609 Qz31e Qz2db Qz455 Qz159 Qze1 Qz17a Qz319.
Import Qz3 Qz32b Qz1 Qz332 Qz454.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzbcc Qzbcd Qz651 Qz19b Qz61c Qz44a Qz8f Qz4d Qz9a Qza1 Qz17b Qz173 Qz51 Qz42 Qz378.
Import asm.
Import lemmas.
Import panLang.
Import Qz4a Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651 Qz61c Qz4f9 Qz2ea.
Import asm.
Import panLang.
Import Qz4a.
Import Qzcfe Qz2ac.
Definition balance_reset:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition balance_scan:=match after_balance_guard with Seq _ (Seq _ (Seq scan _))=>scan|_=>Skip end.
Definition balance_done:=match after_balance_guard with Seq _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Example scan_prefix_shape:after_balance_guard=Seq clear_balance (Seq balance_reset (Seq balance_scan balance_done)) /\
excludes_site lane_store decode_child clear_balance=true /\excludes_site lane_store decode_child balance_reset=true /\
excludes_site lane_store decode_child balance_done=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque balance_scan balance_done decoder_body after_balance_guard clear_balance.
Lemma lane_right {F}(s u:state 64 F)a b q:code s=guest_table ->excludes_site lane_store decode_child a=true ->
reached(Seq a b)s q u ->lane_store q=true ->exists z,evaluate(a,s)=(None,z) /\reached b z q u.
Proof.
intros C Left At Mark;destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & z & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[pose proof(excluded_reach _ _ no_nested_lane _ _ _ _ C Left More);congruence|eauto].
Qed.
Lemma read_balance_length {F}(s t:state 64 F):FLOOKUP(locals t)(strlit "f1")=FLOOKUP(locals s)(strlit "f1") ->
eval t balance_length=eval s balance_length.
Proof. intros H;cbn[balance_length eval];rewrite H;reflexivity. Qed.
Theorem reached_balance_scan {F}(start s u:state 64 F) p xs b ls rt q:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start p s ->
calls_here p(strlit "decode_account_from_leaf")xs ->Qz81.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
reached b(set_locals ls(dec_clock s))q u ->lane_store q=true ->
exists x out len,code x=guest_table /\reached balance_scan x q u /\has_word x account_output_key out /\w2n out+56<=scratchStart /\
eval x balance_length=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Visit Mark;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(lane_passed_guard en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(path_code _ en C _ _ Region)as Cs;destruct(normal_balance_guard st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en clear_balance st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(initialized_output_site start s st p xs decoder_body ls rt clear_balance M Base At Here Enter ClearAt eq_refl)as(out & Out & Ext).
destruct(lane_right _ _ _ _ _ Cs Clear Tail Mark)as(mid & Z & After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(lane_right _ _ _ _ _ Cm Reset After Mark)as(x & Init & Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached balance_scan x q u).
{ destruct(reach_first _ _ _ _ Last)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(balance_scan,_)=_ |- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(excluded_reach _ _ no_nested_lane balance_done y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=account_output_key \/k=strlit "f1" -> FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k balance_reset=true /\framed k clear_balance=true) by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(framed_sound k balance_reset (proj1 Bind) mid x None Init Logic.I);exact(framed_sound k clear_balance (proj2 Bind) st mid None Z Logic.I). }
exists x,out,len;split;[exact Cx|];split;[exact Scan|split;[unfold has_word;rewrite Keep by(left;reflexivity);exact Out|]].
split;[exact Ext|split;[rewrite(read_balance_length st x (Keep _ (or_intror eq_refl)));exact Len|exact Fit]].
Qed.
End Qzcff.
