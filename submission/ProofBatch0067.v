From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0024 ProofBatch0025 ProofBatch0066 ProofBatch0052 ProofBatch0043 ProofBatch0048 ProofBatch0038 ProofBatch0044 ProofBatch0053 ProofBatch0010 ProofBatch0002 ProofBatch0011 ProofBatch0001 ProofBatch0034 ProofBatch0045 ProofBatch0049 ProofBatch0029 ProofBatch0039 ProofBatch0028 ProofBatch0040 ProofBatch0036 ProofBatch0022 ProofBatch0021 ProofBatch0012 ProofBatch0006 ProofBatch0003 ProofBatch0042 ProofBatch0027 ProofBatch0050 ProofBatch0051 ProofBatch0014 ProofBatch0023 ProofBatch0060 ProofBatch0059 ProofBatch0061 ProofBatch0062 ProofBatch0056 ProofBatch0064 ProofBatch0055 ProofBatch0032 ProofBatch0037 ProofBatch0054 ProofBatch0063 ProofBatch0031 ProofBatch0057 ProofBatch0058 ProofBatch0030 ProofBatch0046 ProofBatch0041 ProofBatch0013 ProofBatch0035 ProofBatch0005 ProofBatch0020 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.

Module Qz1400.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Theorem unique_beacon_call_state {F}(start s t:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start beacon_call_site s ->reached Qz1e.entry_call start beacon_call_site t ->s=t.
Proof. intros C A B;destruct beacon_unique_check as[Closed Static];exact(unique_marked_state _ _ Closed Qz1e.entry_call start beacon_call_site s t C Static eq_refl A B). Qed.
End Qz1400.

Module Qz1401.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a9 Qzab6 Qz5bd Qzf7 Qz8e9 Qzcee Qzd14 Qz159 Qz4f Qzcdb Qz8d7 Qz17c ProtectedGlobal Qz1 Qz5d5 Qz23 Qz450 Qz54 Qze3 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz13ff Qz1400 Qzcb8 Qzd41 Qz44f.
Theorem system_payload_witness_geometry input ctxt s0 k b sys p s pl target lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1e.entry_call start body sys ->has_word sys(strlit "target")target ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached body sys p s ->exists nib,FLOOKUP(globals s)nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n target /\w2n sponge_frontier<=w2n target /\w2n target+16<=w2n pl.
Proof.
intros D start Beacon Local Root T Cut U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_beacon_target_payload input ctxt s0 k sys lower target D Root Cut U P T)
as(b' & hdr & bo & arr & pl' & rows & n & bs & Earlier & Visit & _ & _ & _ & _ & (Pl & _) & _).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) Visit Beacon));subst b'.
unfold has_word in Pl;rewrite Local in Pl;injection Pl as <-.
destruct(actual_allocated_system_lookup_word start sys target M (declaration_base _ _ _ D) Root T)
as(post & nib & _ & Nib & Nlo & Sp & _ & Post & _).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(Cp:code post=guest_table)by(rewrite <-(reached_code _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) body sys p s Cs ltac:(vm_compute;reflexivity) At)),
(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) post_fork post _ _ Cp ltac:(vm_compute;reflexivity) Post)).
exact Nib.
Qed.
End Qz1401.

Module Qz1402.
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
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5d.
Import Qz10e0 Qz10e2 Qz10e1 Qzc09 Qz107e.
Import alignment.
Import Qz10e3 Qz1390 Qz111f Qz1180 Qz116d Qz8f2 Qz44f.

Theorem first_beacon_catalog input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b first bo arr pl rows n bs,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\
indexed_block_tables first bs pl rows n bo arr /\
exists hp directory parts buf,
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
destruct(prepared_block_catalog first bs pl rows n bo arr ltac:(lia) Gap ltac:(lia) Prepared)as(front & directory & last & buf & Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
exists front,directory,(Qz110b.directory_segments directory last front),buf;exact Catalog.
Qed.
End Qz1402.

Module Qz1403.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Definition block_before_output {F}(start before:state 64 F)upper ws lo hi bs storage:Prop:=
w2n upper<=w2n heap_limit /\w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\hi<=w2n ws /\w2n ws+8<=w2n upper /\
FLOOKUP(globals before)(strlit "ws")=Some(ValWord ws) /\registered_witness_layout start before ws lo hi /\
FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=w2n upper /\linked_block_index before bs /\
leaf_table_slot before bs 32(table_address storage) /\reusable_instance_ready before upper storage /\table_bytes storage=20 /\hi<=w2n(table_address storage).
End Qz1403.

Module Qz1404.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz11ce Qzc87 Qzc0d Qz889 Qz1c6 Qzc86 Qz8f3 Qz8eb Qz17c Qz318 Qz8d4 Qz18 Qz63 Qz159 Qz4f Qz3ab Qz41a Qz44f Qz5 Qz3 Qz1 Qzc08 Qz670 Qzc3f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Example validation_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init header_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_validation_keeps_witness_cache {F}(en out:state 64 F) hp fp sp digits ws bs item lo hi rv:
mapped en ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n ws ->w2n digits+640<=w2n ws ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
witness_storage_cache en hp ws item ->sponge_block_table en hp ->block_witness_forest en ws bs lo hi ->
header_digit_words en digits ->evaluate(header_body,en)=(Some(panSem.Return rv),out) ->
exists stop,heap_ptr_at out stop /\ w2n hp<=w2n stop /\ w2n stop<=w2n heap_limit /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
witness_storage_cache out stop ws item /\ sponge_block_table out stop /\block_witness_forest out ws bs lo hi /\
(forall a,w2n digits+640<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory out a=memory en a).
Proof.
intros M Ptr Ord Scratch Sponge Digit Bs Older Cache Tab Forest Writes Run.
destruct(returning_validation_words en out hp digits hp fp sp rv M Ptr Ord
(N.le_refl _) Scratch Writes Run)as((stop & Stop & Grow & Max) & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(W:w2n ws<=w2n bs).
{ pose proof Cache as(_ & _ & _ & Low & _).
pose proof(Older (table_address item) 88 (or_introl (conj eq_refl eq_refl)))as End.
lia. }
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (header_body,en)
(proj1 M) validation_keeps_witness_pointer _ _ Run)as RetWs.
pose proof(run_keeps_key _ _ (proj1 block_pointer_after_init) (header_body,en)
(proj1 M) eq_refl _ _ Run)as RetBs.
exists stop;split;[exact Stop|split;[exact Grow|split;[exact Max|split;[now rewrite RetBs|]]]].
split.
- refine(witness_cache_word_frame en out hp stop ws item Cache Grow Dom Byte RetWs _).
intros a A B;apply Keep;lia.
- split.
+ refine(sponge_block_table_owner_frame en out bs hp stop Tab Bs Grow RetBs Dom _).
intros a A B;apply Keep;lia.
+ split;[|exact Keep].
refine(block_witness_forest_frame en out ws bs hp lo hi Forest (proj1 Ptr)
(ex_intro _ stop(conj Stop(conj Grow Max)))RetBs RetWs _).
intros a Low High;apply Keep;lia.
Qed.
End Qz1404.

Module Qz1405.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1404 Qz11ce Qz11c8 Qz11c7 Qz624 Qz625 Qzc87 Qzcaa Qzc88 Qzc0d Qz1c6 Qz8ea Qz8f3 Qz8f4 Qz6ad Qz318 Qzc76 Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz3ab Qz5d5 Qz31b Qzc53 Qzc08 Qz8f Qz173 Qz8f5 Qz890 Qzc3f.
Import Qz11cd.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example validation_digit_observer:
digit_observer_checked(before_call "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:before_call "validate_header" validation_site=true.
Proof. vm_compute;reflexivity. Qed.

Import Qze2f.

Theorem initialized_environment_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists out hp ws bs item,reached Qz1e.entry_call start environment_setup out /\
reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache out hp ws item /\ sponge_block_table out hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest out ws bs lo hi /\registered_witness_layout start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(initialized_witness_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & (h & fp & sp & P & O) & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(reached_digit_workspace start s (before_call "validate_header") validation_site M Base
(declared_workspace_zero _ _ D) validation_digit_observer validation_digit_mark Visit)
as(digits & DigitOrigin & W & _).
pose proof Workspace as(Sponge & _ & (d & Orig & Below) & _).
unfold heap_ptr_at in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as <-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M Base Visit)as Scratch.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys
(proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Run & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=
Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz1e.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Normal). }
pose proof(validator_division_frame start en digits M At W)as Writes.
destruct(returning_validation_keeps_witness_cache en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)
as(stop & Ptr & Grow & Limit & Record & Own & Read & Graph & Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry)) digits DigitOrigin)as DigitsHi.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(registered_witness_layout start mid ws lo hi).
refine(registered_witness_layout_frame start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qz1405.

Module Qz1406.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1405 Qz11ce Qz11c8 Qzc0d Qz889 Qz1c6 Qzc63 Qzcac Qzc60 Qzfc Qz4fa Qz2e9 Qz3b8 Qz4f9 Qz4ff Qz1c2 Qz8f5 Qz8eb Qz17c Qz318 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz3ab Qz5d5 Qz31b Qzc53 Qzc08 Qz8f Qz173 Qze50 Qz8f3 Qz334 Qz335 Qz87 Qzc3f.
Import Qz11cd.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init (before_mark(before_call "execute_block")environment_setup)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qze2f.

Theorem initialized_execute_suffix_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists t hp ws bs item,reached Qz1e.entry_call start execute_suffix t /\
reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at t hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache t hp ws item /\ sponge_block_table t hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(initialized_environment_witness_cache input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(environment_arenas start s lower M Base Prior Saved Visit
ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(h & fp & sp & P & O).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Check & _).
destruct(before_mark_state _ _ _ _ _
(lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Path))as(last & Run & Mg).
pose proof(f_equal snd Mg : globals last=globals t)as G.
pose proof(f_equal fst Mg : memory last=memory t)as Data.
assert(Credit:allocated_through(w2n h)(globals t)).
{ rewrite <-G;refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _)
(before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop & Ptr & Grow & Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite <-G;exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 Ms)
environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-G;exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms)
eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite <-Data;exact(before_execute_words s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(witness_cache_word_frame s t h stop ws item Cache Grow Dom Byte WsKeep (fun a _ Low=>Keep a Low)).
- split.
+ exact(sponge_block_table_frame s t h stop Tab Grow BsKeep Dom (fun a _ Low=>Keep a Low)).
+ exists lo,hi;split;[exact SourceLow|split].
* exact(block_witness_forest_frame s t ws bs h lo hi Forest (proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep (fun a _ Low=>Keep a Low)).
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem initialized_execute_body_witness_cache_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists en hp ws bs item,reached Qz1e.entry_call start block_body en /\
reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at en hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache en hp ws item /\ sponge_block_table en hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest en ws bs lo hi /\registered_witness_layout start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_witness_cache input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & Facts).
assert(Cs:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p & en & Call & Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys
(child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz1406.

Module Qz1407.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1406 Qz11ce Qz11c8 Qzc0d Qz889 Qz1c2 Qz1c3 Qzcb2 Qzcaf Qzd44 Qzcb0 Qzd43 Qzcac Qz5f7 Qz5d5 Qz31b Qz3ab Qz8f5 Qz17c Qz318 Qz8ea Qz4f9 Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc08 Qz173 Qze50 Qz8f3 Qzc3f.
Import Qz11cd.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_body=true.
Proof. vm_compute;reflexivity. Qed.

Import Qze2f.

Theorem initialized_builder_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1e.entry_call start bal_initialization_site b /\
reached bal_initialization_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(initialized_execute_body_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(q & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
change(heap_ptr_at s hp)in H.
change(witness_storage_cache s hp ws item)in Cache.
change(sponge_block_table s hp)in Tab.
change(registered_witness_layout start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached block_body en output_init s)
by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(q & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(q & out & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(allocate_output,s)=(None,?mid),
Clear:evaluate(clear_output,?mid)=(None,?out) |- _=>
set(output:=out)in *;
destruct(initialize_output_table s mid output bo bo fp sp Ms P O (N.le_refl _) Tab Alloc Clear)
as(Out & Room & Pa & Oa & KeepTable);
destruct(initialized_output_prefix_frame s mid output bo bo fp sp Ms P O (N.le_refl _) Alloc Clear)
as(_ & BsClear & KeepClear)
end.
assert(Ready:block_output_layout output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(heap_next bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached block_body en output_tail output)
by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(prefix_crosses_factories _ output sys bo bo Mo Ready R4)
as(b & Path & Tail & Layout & (_ & BsFactory & KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_ & _ & (stop & Ptr & Grow & Limit) & _).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Men) execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)
by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(witness_cache_word_frame s b bo stop ws item Cache ltac:(lia) Dom Byte WsKeep (fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
exists lo,hi;split;[exact SourceLow|split].
+ assert(Frontier:allocated_through(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(now rewrite BsFactory,BsClear).
exact(block_witness_forest_frame s b ws bs bo lo hi Forest (proj1 P)
Frontier Key WsKeep (fun a _ Low=>Keep a Low)).
+ pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qz1407.

Module Qz1408.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1407 Qz11ce Qz11c8 Qzc0d Qz889 Qzcc1 Qzcc3 Qzcb8 Qzcb0 Qzcaf Qzd46 Qzcb7 Qzd43 Qz5d5 Qz31b Qz3ab Qz8f5 Qz17c Qz318 Qz8ea Qz4f9 Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc08 Qz173 Qze50 Qzc3f Qzc3e.
Import Qz11cd.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table) lo buf:
initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop & _ & Room & _ & Rest);specialize(IH stop Rest);lia.
Qed.

Local Example builder_prefix_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init bal_initialization_site=true.
Proof. vm_compute;reflexivity. Qed.

Import Qze2f.

Theorem initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
installed_builder_regions b (w2n bo+88) /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(initialized_builder_witness_cache input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & bo & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Layout & fLo & fHi & WitnessLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit
ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & ret & E & Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Ms) eq_refl Tail)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & out & Sk & Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _
(child_code _ _ _ _ (proj1 Ms) E) eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
match goal with Run:evaluate(bal_call,s)=(None,?st)|-_=>
set(b:=st)in *;pose proof(returning_bal_table s b bo bo Ms A Layout Run)as Out;
destruct(returning_builder_regions s b (w2n hp) Ms A (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Run)
as(Regions & lo & Low & _ & BsKeep & Keep);
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin & buf & stop & Front & Ptr & Align & (Room & Limit) & Key & Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached bal_initialization_site s beacon_call_site b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms)
builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_ & _ & (cursor & Current & End & _) & _).
unfold heap_ptr_at in H;rewrite H in Current;injection Current as <-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(witness_cache_word_frame s b hp stop ws item Cache ltac:(lia) Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+ exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+ exists fLo,fHi;split;[exact WitnessLow|split].
* assert(Frontier:allocated_through(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(block_witness_forest_frame s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qz1408.

Module Qz1409.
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
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz127f.
Import Qzef0.
Import Qz6aa Qzd5e Qzc0c Qz8cb Qz6a6 Qz1282 Qz1281 Qzc0b Qze96.
Lemma ordered_linked_row {F}(s:state 64 F)owner lo hi hp rows row:
sourceBase<=w2n lo ->w2n hi<=w2n hp ->row_compatible row ->List.In row rows ->
records_in_order s owner lo hi rows ->exists item,leaf_table_slot s owner(record_offset row)(table_address item) /\
truncate_row s hp item /\table_bytes item=record_key_size row /\w2n lo<=w2n(table_address item).
Proof.
intros Base Top Compat In Rs.
destruct(ordered_row_member s owner lo hi rows row In Rs)as(tab & stop & Low & (Slot & Span & Empty) & Bound).
destruct(empty_row_instance s tab stop row ltac:(lia) Compat Empty)as(item & Addr & Size & Str & B & W & Wide & Contents).
exists item;rewrite Addr;split;[exact Slot|split;[|auto]].
apply(widen_truncate_row s stop hp item ltac:(lia)).
split;[split;[exact B|split;[exact W|split;[exact Wide|now apply fresh_contents_reusable]]]|].
left;rewrite Addr;destruct Empty as(ks & ns & ord & half & _ & _ & Root & _);exact Root.
Qed.


Theorem fresh_block_lookup_row {F}(s:state 64 F)bs hp:
sourceBase<=w2n(heap_next bs(n2w 80)) ->w2n(block_key_address bs)<=w2n hp ->heap_ptr_at s hp ->
initial_block_tables s bs ->linked_block_index s bs.
Proof.
intros Base Top Ptr (_ & _ & Rs).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(ordered_linked_row s bs _ _ hp _ _ Base Top (block_row_compatible _ In) In Rs)as(a & Slot & R & Width & Low).
exists hp,a;exact(conj Ptr(conj Slot(conj R Width))).
Qed.
End Qz1409.

Module Qz140a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz54 Qz4f Qz44f Qze97 Qz1281 Qze2f Qzc08.
Open Scope N_scope.
Definition ordered_replay_block {F}(s:state 64 F)(ws bs:word 64)storage:Prop:=
w2n ws+8<=w2n bs /\w2n bs+80<=w2n(table_address storage) /\
forall tab,leaf_table_slot s bs 72 tab ->w2n bs+80<=w2n tab.
End Qz140a.

Module Qz140b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz159 Qz5 Qze1 Qz81 Qz1e Qz3 Qz4f Qz67 Qz44f Qze2f Qz1281 Qz330 Qz5d5 Qz6aa Qzc0c Qz184 Qzcb8 Qz1c6 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qz1403 Qz1408 Qzd58 Qz11cd Qzc3f Qz1400 Qz1409 Qz8f2 Qzc0b Qz6a5 Qz6a4 Qzcfc Qzcaf Qzc0d Qz63 Qzb00 Qz173 Qz450 Qzd41.
Import Qz140a Qzd4.
Theorem initialized_ordered_replay_block input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b hp ws lo hi bs storage,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\block_before_output start b hp ws lo hi bs storage /\ordered_replay_block b ws bs storage.
Proof.
intros D start Sys Cut U P.
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut U P)
as(b & hp & ws & bs & bo & item & At & Path & H & Limit & Bs & Older & Work & Cache & Layout & Builder & lo & hi & (Floor & High) & Forest & Reg).
destruct(initialized_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b' & hdr & bo' & arr & pl & rows & n & bs' & At' & _ & (_ & Head & (top & Ptr & Amt) & _) & _ & _ & (_ & Bs' & _ & _ & Low & End & _) & Key & Initial & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(unique_beacon_call_state start b b' C At At')as ->.
rewrite Bs in Bs';injection Bs' as <-. unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
pose proof Initial as(Base & KeyLow & Rs).
assert(Member:List.In(Build_record_table 32 20 24 32)(block_rows++[account_index_table]))by(cbn[block_rows List.app List.In];tauto).
destruct(ordered_linked_row b' bs (heap_next bs(n2w 80))(block_key_address bs) hp (block_rows++[account_index_table])(Build_record_table 32 20 24 32) ltac:(pose proof Base;lia) ltac:(lia) (block_row_compatible _ Member) Member Rs)
as(storage & Slot & Row & Width & Bound).
pose proof(proj2(proj2(proj2 Forest)))as Hi.
pose proof Cache as(Ws & _ & _ & Gap & _).
assert(WsBs:w2n ws+40<=w2n bs)by(specialize(Older _ _ (or_introl(conj eq_refl eq_refl)));lia).
assert(StorageLow:hi<=w2n(table_address storage))by lia.
exists b',hp,ws,lo,hi,bs,storage;split;[exact At'|split;[exact Path|split;[exact H|]]].
split.
2:{ split;[lia|split;[lia|]].
assert(Ix:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(ordered_linked_row b' bs (heap_next bs(n2w 80))(block_key_address bs) hp _ _ ltac:(lia) ltac:(lia)(block_row_compatible _ Ix)Ix Rs)as(index & Index & _ & _ & Order).
intros tab (_ & Word);destruct Index as(_ & Val);change(gas_cell b' bs 72=panSem.Word(table_address index))in Val;rewrite Word in Val;injection Val as ->;lia. }
unfold block_before_output;split;[exact Limit|split;[lia|split;[exact High|split;[exact Hi|split;[lia|split;[exact Ws|split;[exact Reg|split;[exact Bs|split;[lia|split;[|exact(conj Slot(conj(proj1 Row)(conj Width StorageLow)))]]]]]]]]]].
exact(fresh_block_lookup_row b' bs hp ltac:(lia) ltac:(lia) H Initial).
Qed.
End Qz140b.

Module Qz140c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qz184 Qz44f Qzc06 Qz378 Qzc01 Qz6aa Qzd1f Qzd52 Qzd4f Qzd4 Qz4a Qzdf7.
Lemma find_represented_catalog_row {F}(s:state 64 F)bs rows members spec:
List.Forall2(represents_block_row s bs)rows members ->List.In spec rows ->
exists r,List.In r members /\represents_block_row s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item & I & R);exists item;split;[now right|exact R].
Qed.
Theorem active_group_journal_read_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp:
active_block_transaction_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->heap_ptr_at s hp ->
w2n sponge_frontier<=w2n bs ->
(forall b k,journal_output_regions(block_key_address bs)log bo arr b k ->segment_apart b k bs 80) ->
exists tab,owned_block_read_layout s hp bs tab(journal_output_regions(block_key_address bs)log bo arr).
Proof.
intros(top & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & B & _ & Bl & Tr & Unique & Gr & Bounds) Hp Floor Sep.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(find_represented_catalog_row s bs _ _ account_index_table Bl (ltac:(apply in_or_app;right;now left)))
as(r & In & Slot & Width & Stride).
change(table_bytes r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(Ready & Apart).
assert(Shape:r=address_table(table_address r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(table_address r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(table_address r)88 (or_introl (or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))) Head)as S.
unfold segment_apart in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(table_address r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(address_instance_as_table s hp (table_address r)(table_arrays_at r)).
- now rewrite <-Shape.
- rewrite <-Shape;intros b k p m R S;exact(Apart b k p m (or_introl(or_intror(or_intror(or_intror(or_introl R))))) S).
Qed.
End Qz140c.

Module Qz140d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Theorem snapshot_recovers_block_views {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf parts records zones:
heap_ptr_at s hp ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones ->
separated_builder_index s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones ->
block_catalog_views s hp bs parts records zones.
Proof.
intros Hp (old & fresh & B & T & G & Sep) Index.
destruct(Index hp old fresh Hp B T G)as(r & Key & _ & _ & Ready & _ & _ & Safe).
split.
- intros items Bind All.
assert(E:items=old).
{ apply(bound_instance_list_unique s hp hp bs _ items old Bind B All).
intros x In;exact(proj1(proj1 G x(in_or_app _ _ _ (or_introl In)))). }
subst items;intros x I;exact(Sep x(in_or_app _ _ _ (or_introl I))).
- intros q K Q;rewrite Key in K;injection K as Eq.
assert(r=q)by(exact(reusable_address_unique s hp hp r q (fresh_instance_is_reusable s hp r Ready)
(fresh_instance_is_reusable s hp q Q) Eq));now subst.
Qed.

Theorem scan_recovers_prior_withdrawal_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
block_payload_words s pl rows n bs ->(exists idx,journal_output_state s bo arr idx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
w2n arr+128<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros (hp & old & fresh & H & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & G & Bounds)
(top & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Payload Journal Log Buf Al Lo End Before KeyEnd.
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
destruct(Ix hp old fresh H Bl Tr G)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+ split.
* intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(Q & Sep).
split;[exact Q|intros b k p m R S;exact(Sep b k p m (or_introl R) S)].
* intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+ split;[rewrite map_app in Unique;exact(NoDup_app_remove_r _ _ Unique)|split;[intros b k R;exact(Bounds b k(or_introl R))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes [Prefix|[(-> & ->)|(peer & In & Segment)]] Piece.
* exact(Apart b len p bytes (or_introl Prefix)Piece).
* pose proof(proj2(instance_span s hp r p bytes Ready Piece));right;lia.
* apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+ exact(snapshot_recovers_block_views s hp bs pl rows n bo arr tx log buf parts records zones H Snap Ix).
+ destruct Regions as(B & _ & Cell & K & S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj B(conj Cell(conj K S))))))).
Qed.
End Qz140d.

Module Qz140e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7.
Import Qz184 Qz44f Qzc06 Qz378 Qzc01 Qz6aa Qzd1f Qzd52 Qzd4f Qzd4 Qz4a Qzdf7.
Import Qz6ac.
Import Qz140c Qz140d Qz13ac.
Import Qzccc Qzfda Qz6ad Qz81 Qz54 Qz5ff Qz3ab Qz159 Qz1c7.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_early_catalog_cells(pl bo a:word 64):Prop :=
List.In a [(pl+n2w 48)%w;(pl+n2w 56)%w;(bo+n2w 56)%w;(bo+n2w 64)%w].
Lemma early_catalog_field_owned bs pl rows n log bo arr builder tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->system_early_catalog_cells pl bo a ->
exists b len,withdrawal_block_regions bs pl rows n log bo arr builder tx b len /\contained_word b len a.
Proof.
intros P B [<-|[<-|[<-|[<-|[]]]]].
all: first [exists pl,64;split;[right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]
|exists bo,72;split;[right;right;right;left;left;right;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia]].
Qed.
Lemma early_catalog_fields_from_region_frame {F}(s t:state 64 F)bs pl rows n log bo arr builder tx:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->
(forall b len a,withdrawal_block_regions bs pl rows n log bo arr builder tx b len ->
contained_word b len a ->memory t a=memory s a) ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros P B Keep a Cell;destruct(early_catalog_field_owned bs pl rows n log bo arr builder tx a P B Cell)as(b & len & R & Own).
exact(Keep b len a R Own).
Qed.
End Qz140e.

Module Qz140f.
Import Base Classical.
Import words.
Import Qz140e Qz4a.
Open Scope N_scope.

Lemma early_system_cells_outside_scratch (pl bs scratch bo:word 64):
w2n pl+64<=w2n bs ->w2n bs<=w2n scratch ->w2n scratch+52<=w2n bo ->
w2n bo+72<=dimword 64 ->forall a,system_early_catalog_cells pl bo a ->
w2n pl<=w2n a /\ (w2n a+8<=w2n scratch \/ w2n scratch+52<=w2n a).
Proof.
intros P B S E a [<-|[<-|[<-|[<-|[]]]]];
rewrite frame_slot_offset by lia;lia.
Qed.
End Qz140f.

Module Qz1410.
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
Import Qz13a3 Qz11e5 Qz1191 Qz1393 Qz118b Qzd64 Qz8b7 Qz13a9 Qzce6 Qz8cc Qz8c7 Qzde0 Qzbfc Qz13aa Qz13ab Qz7 Qz44f Qz1c3 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz1c6 Qz5d5 Qz1 Qz8f2 Qz54 Qz23 Qz450 Qz10aa Qzdf7 Qz6ad Qz8d7.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz1401 Qz140e Qz140f Qz11e6 Qzd57 Qzd41 Qzd5d Qz670 Qzd5e Qz8f2 Qz6ac Qz159 Qz4a Qzcb8 Qzd14 Qzcee Qz8e9.
Import Qz31b.
Theorem ext_code_keeps_catalog_cells input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
reached body sys ext_body en ->has_word sys(strlit "target")target ->has_word en(strlit "addr")target ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,system_early_catalog_cells pl bo a ->memory last a=memory en a.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys ext_body en pl target lower D Beacon Local Root T Time U P Visit)
as(nib0 & N0 & Nlow & Sponge & PlLow).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(early_system_cells_outside_scratch pl bs (block_key_address bs) bo PlEnd ltac:(lia) ltac:(lia) ltac:(lia) a Field)as(Above & Apart).
destruct(early_catalog_field_owned bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(lia) ltac:(lia) Field)as(base & len & R & W).
refine(proj2(output_active_catalog_ext_code_regions bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv (fun st=>memory st a=memory en a) D Out Ext (conj Tables Cat)
Floor ltac:(lia) Low Near Addr U P (fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen) eq_refl _ Run Cut)).
intros v z ret AtV (Group & _) TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len (or_introl R))as(_ & _ & Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ v pl target lower D Beacon Local Root T Time U P AtW)
as(nib & Nib & NibLow & Sp & _).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold contained_word in W;lia).
refine(eq_trans _ Seen).
apply(witness_word_kept v z a ret (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia) ltac:(lia) U P Witness TimeZ).
Qed.
End Qz1410.

Module Qz1411.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e5 Qz1191 Qz118b Qzd64 Qz8b7 Qzdfe Qze18 Qz621 Qze01 Qzdc8 Qze05 Qz8cc Qzde Qz184 Qz3d2 Qz1c3 Qz44f Qz8f2 Qzd4 Qz54 Qz1c6 Qz5d5 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qzd65 Qze31 Qz13bd Qz13a0 Qze40 Qz118e Qz4a Qze77 Qze11 Qzd0e Qz870 Qz3e4 Qz17c Qzd66 Qzdf7 Qzd5e Qz1c7 Qzd6f Qz662 Qz670 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz13be Qz1410 Qz140e Qzcb8 Qz1393.

Theorem dispatch_catalog_word_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(leaf_table_slot post msg 152 first /\message_warm_handle post child msg) /\
message_tables_owning post bs tx msg fence first owns /\
forall a,system_early_catalog_cells pl bo a ->memory post a=memory s a.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & recipient & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
rewrite TargetWord in Word;injection Word as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ target rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx target 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(base & len & Region & W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before input ctxt s0 k out sys s ent ef target lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(Handles:leaf_table_slot post msg 152 first /\message_warm_handle post child msg).
{ assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
-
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
}
split;[exact Handles|split;[exact FinalTables|]].
intros a FieldA.
pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(withdrawal_catalog_before_forget ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Before)as Scans.
pose proof(ext_code_keeps_catalog_cells input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val
D Beacon PlLocal Out Sys (reached_trans _ _ _ _ _ _ Dispatch Visit) TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia) U P Call Cut a FieldA)as Saved.
change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite Saved.
change(memory(state_frame ent)a=memory s a);now rewrite En,Same.
Qed.
End Qz1411.

Module Qz1412.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz13be Qz118b Qzd64 Qz8b7 Qz1194 Qz118e Qz184 Qz4a Qze11 Qzde Qz3d2 Qz107e Qzdc9 Qze06 Qze0b Qze2a Qze23 Qze10 Qzd62 Qze01 Qze1e Qzaa3 Qz9d Qz54 Qze3 Qz81 Qze1 Qz18 Qz1e Qz5 Qz3 Qz13c5 Qzd66 Qz662 Qzd65 Qzd4 Qz159 Qz4f Qz7ca Qz1c7 Qz1 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate.

Import Qze51 Qzde Qz8b1 Qz18 Qz1e Qz5d5 Qz8b8 Qzd5d Qzddd Qz159 Qz4f.
Import Parameters.
Import Qz382 Qz3b4 Qze24 Qz4e8 Qz621 Qze09.
Theorem catalog_words_through_delegation {F}(start en s t:state 64 F)lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns (protect:word 64->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start dispatch_body en ->
reached dispatch_body en after_dispatch_recipient_code s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
active_child en child ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->has_word s(strlit "msg")msg ->
leaf_table_slot s msg 152 first ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
(forall copied last key stop,reached dispatch_body en dispatch_copy_rest copied ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) ->
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory copied a) ->
forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros M0 Base Root Site U P Ev Cells Fr Link Msg First Handle G C Warm Run Time Rest a Protected Low.
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Root Site))as M.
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
pose proof(withdrawal_catalog_before_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(Older:memory gate a=memory s a)by(change(memory(state_frame gate)a=memory s a);now rewrite Frame).
pose proof WarmGate as(h0 & os & fs & ws & H0 & A0 & Max & BsEnd & TxEnd & Gap0 & MsgEnd & FEnd & _).
assert(EndTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ Here)as T;rewrite Run,Eval in T;cbn[snd]in T;lia. }
assert(Final:forall arm,reached delegation_guard_tail gate after_delegation_test arm ->
evaluate(after_delegation_test,arm)=(Some(panSem.Return rv),ended) ->memory ended a=memory arm a).
{ intros arm FinalAt FinalRun.
change(w2n h0<=scratchStart)in Max.
refine(final_dispatch_heap_word start en arm ended lower child msg rv a M0 Base U P Root Ev Cells Fr Link
(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here FinalAt)) ltac:(lia) _ _ FinalRun EndTime);
intros Eq;subst a;rewrite frame_slot_offset in Low by(pose proof(w2n_lt h0);lia);lia. }
change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory ended a=memory s a).
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ subst raised;destruct Skip as(Next & Finish);rewrite(Final gate Next Finish);exact Older. }
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz7ca.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(head0 & os1 & fs1 & ws1 & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(CopyFrame:memory copied a=memory gate a).
{ unfold heap_ptr_at in H0,Ptr;rewrite H0 in Ptr;injection Ptr as <-;apply Keep;left;lia. }
assert(Write:memory last a=memory gate a).
{ destruct raised.
- change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1(path_mapped _ _ _ _ Mg At)) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory;now rewrite Memory.
- rewrite(Rest copied last hp stop (reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here At))
Tail Key Al Room New Gc Cc FirstCopied WarmHandle a Protected Low);exact CopyFrame. }
assert(Arm:memory arm a=memory gate a)by(change(memory(state_frame arm)a=memory gate a);now rewrite End).
unfold delegation_exit in Back;destruct raised;[subst arm|destruct Back as(Next & Finish);rewrite(Final arm Next Finish)];now rewrite Arm.
Qed.
End Qz1412.

Module Qz1413.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13a0.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem owned_catalog_mark_transaction_regions ceiling(s t:state 64 F) addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & Words).
split.
2:{ intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem owned_catalog_mark_block_regions ceiling(s t:state 64 F) addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_before ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & Words).
split.
2:{ intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qz1413.

Module Qz1414.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz13a0 Qzd65 Qz8b7 Qz8c3 Qz8f2 Qzdd9 Qz8d7 Qzcdb Qz1c6 Qz8b8 Qz54 Qz7 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz13b7 Qz1413 Qz670.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem owned_optional_catalog_word ceiling (s t:state 64 F) addr rv base len a:
owns base len ->contained_word base len a ->
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last /\memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t /\memory t a=memory s a.
Proof.
intros Owned Cell M Cat Q Addr Witness Run.
refine(owned_catalog_optional_observer owns (fun u=>CBefore ceiling u /\memory u a=memory s a)
_ _ _ s t addr rv M (conj Cat eq_refl) Q Addr _ Run).
- intros u v Frame [Cu Word];split;[exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
change(memory(state_frame v)a=memory s a);now rewrite Frame.
- intros u v key Mu [Cu Word] Query Key Mark.
destruct(owned_catalog_mark_transaction_regions bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv & Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v key r Mu [Cu Word] Query Key Mark.
destruct(owned_catalog_mark_block_regions bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv & Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v r Here [Cu Word] End Time;destruct(Witness u v r Here Cu End Time)as(Cv & Keep);exact(conj Cv(eq_trans Keep Word)).
Qed.
End OwnedAccountLookup.
End Qz1414.

Module Qz1415.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a0 Qz13b7 Qz13b8 Qzd65 Qze40 Qze19 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz8b7 Qzd64 Qz1157 Qz114e Qz8f2 Qz8d7 Qz1099 Qz1c3 Qz23 Qz44f Qz8e9 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qzcb8 Qz1414 Qz1401 Qzcee Qzd14 Qz31b Qz159 Qzd5d Qz670 Qzd5e Qz7.
Theorem system_owned_optional_word_in_region input ctxt s0 k b out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->contained_word base len a ->w2n pl<=w2n a ->
reached Qz1e.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1e.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_word bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv base len a Owned Word (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ en pl target lower D Beacon Pl Sys Target Tsys U P AtW)as(nib0 & N0 & Nlow & Sponge & PlLow).
pose proof Warm as(h0 & os & fs & ws & Hp & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len Owned)as(_ & _ & Top).
apply(witness_word_kept en last a v (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Visit));[|exact End].
exact(initialized_witness_word input ctxt s0 k en last h0 nib0 a lower v D Visit Hp Hi ltac:(destruct Word;lia) N0 ltac:(lia) ltac:(lia) U P End Ct'). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qz1415.

Module Qz1416.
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
Import Qz13b9 Qz13a0 Qz1194 Qzab5 Qzbfc Qz109b Qz450 Qz118b Qzd65 Qzddc Qzddd Qze40 Qz8b7 Qzd64 Qz8f2 Qz1c3 Qz23 Qz44f Qz64 Qz54 Qz906 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1415 Qz4f Qz159 Qzcb8 Qzd5d Qz670 Qzd5e.
Theorem system_owned_account_word_in_region input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->contained_word base len a ->w2n pl<=w2n a ->
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\memory z a=memory s a).
{ apply(system_owned_optional_word_in_region input ctxt s0 k b0 out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a
Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\memory mid a=memory b a ->Catalog t /\memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ pose proof Warm as(h0 & os & fs & ws & Hp0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as <-.
destruct(Bounds base len Owned)as(_ & _ & Limit);apply Keep;destruct Word;lia. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.



Theorem system_owned_account_word input ctxt s0 k b0 out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->w2n pl<=w2n a ->
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned _ Word Low.
exact(system_owned_account_word_in_region input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low).
Qed.
End Qz1416.

Module Qz1417.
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
Import Qz13ba Qz13a0 Qz13bc Qz118e Qze31 Qz118b Qzd65 Qzdf7 Qze41 Qz621 Qze40 Qz8b7 Qz8f2 Qz1c3 Qz23 Qz44f Qzbfc Qz906 Qz54 Qz5d5 Qz1c6 Qz5 Qz3 Qze1 Qz81 Qz1 Qz18 Qz1e Qz2ac Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Import Qz1416 Qz1196 Qz11e5 Qz10aa Qz6ac Qzcb8 Qzd5d Qz670 Qzd5e.
Theorem system_owned_ext_code_word input ctxt s0 k b0 out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
owns base len ->withdrawal_block_regions bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a0 ->w2n pl<=w2n a0 ->
(w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0) ->
reached Qz1e.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Beacon Pl Target Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\memory mid a0=memory s a0).
{ apply(system_owned_account_word input ctxt s0 k b0 out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0
Cover CellFit BufFit ltac:(lia) D Beacon Pl Target Owned Region Word Low Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(active_code_region_operand code_entry post bs pl rows count bo arr tx log (BuilderKeyBuffer buf) v a0
(path_mapped _ _ _ _ Mo Full) Active Sk ltac:(lia) ltac:(lia) CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End Qz1417.

Module Qz1418.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze22 Qz13c2 Qz13c4 Qz118e Qz1194 Qzd65 Qzd66 Qze40 Qz8b7 Qzde Qz184 Qze0b Qzaa3 Qz118b Qz159 Qz662 Qz670 Qzd4 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz1 Qz54 Qze3 Qz2ac.

Open Scope N_scope.
Local Opaque evaluate.

Import Parameters.
Import Qz13c5 Qze21 Qz4d Qze1f Qz4a.
Theorem finished_warming_catalog_words {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns (observe:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
(forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
forall b len a,observe b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Ranges Run.
set(W:=fun s:state 64 F=>forall b len a,observe b len ->contained_word b len a ->memory s a=memory copied a).
assert(FeeKeep:forall (u v:state 64 F) fee, mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
(fun s=>withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte;split;[|intros b len a Seen Cell;now rewrite Mem].
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
exact(proj2(active_catalog_older_frame_before copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge [Before Saved];split;[|intros b len a Seen Cell;rewrite(FeeKeep s t fee Ms Es Charge a ltac:(pose proof(Ranges b len Seen);destruct Cell;lia));apply Saved with b len;assumption].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(returning_delegation_fee_catalog_before s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write [Before Saved];split.
2:{ intros b len a Seen Cell;specialize(Ranges b len Seen)as(L & Size & Below & Limit).
pose proof Tables as(hp & old1 & fresh1 & warm1 & Ptr & _).
rewrite(warm_message_observes_segment s t child first key bs tx msg fence first owns hp b len Ms Name Es Ss Field Tables Ptr L Size Below Write a Cell);exact(Saved b len a Seen Cell). }
exact(proj2(warm_message_retains_fenced_catalog s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qz1418.

Module Qz1419.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66 Qzd62 Qze1d Qze0b Qze1e Qz9a6 Qzdf2 Qze22 Qze10.
Import Qze2a Qze41 Qze31.
Import Qze30.
Import Qz8b7 Qz3d2 Qzaa3 Qz4e8 Qz1417 Qz1418 Qz118e Qz13a0 Qz8b1 Qz621 Qze11 Qze51 Qzcb8 Qzd5d Qzde Qze27 Qzd4.
Theorem delegated_return_keeps_word input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:
let owns:=add_interval parent key stop in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b0 ->has_word b0(strlit "pl")pl ->has_word sys(strlit "target")target ->
reached Qz1e.entry_call start output_init out ->reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch dispatch_copy_rest copied ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
active_child dispatch child ->handler_frame_cells child ->frame_record child ->gas_cell dispatch child 112=Word msg ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
has_word copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
leaf_table_slot copied msg 152 first ->message_warm_handle copied child msg ->
message_tables_owning copied bs tx msg fence first owns ->withdrawal_catalog_before copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->contained_word base len a ->
w2n pl<=w2n a ->(w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a) ->
88<=w2n a ->w2n a+8<=w2n msg ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab & Ec & Wc & Fd);rewrite(proj2 First)in Fd;injection Fd as <-.
assert(Slot:leaf_table_slot copied child 168 first)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof Group as(h & old & fresh & warm & Hp & _ & Max & BsEnd & TxEnd & GapF & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall (b:word 64) len,b=n2w 88 /\len=w2n msg-88 ->88<=w2n b /\24<=len /\w2n b+len<=w2n first /\w2n b+len<=scratchStart).
{ intros b len0 [-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop parent Al Gap)]).
destruct(finished_warming_catalog_words copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _
(fun b len Own=>or_introl(Cover b len Own)) Mc Fr K Ec Slot First Group Catalog (proj1 Query)(proj2 Query) Obs Run)
as(warmed & fin & Warm & TailRun & Back & Kw & Gw & Cw & WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last0 & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(entry_state:=ex)in * end.
assert(Tm:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) entry_state)
by(exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) warmed entry_state eq_refl(conj Gw Cw))).
pose proof(system_owned_ext_code_word input ctxt s0 k b0 out sys dispatch entry_state ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)target base len a
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf Early Arr Order D Beacon Pl Target (or_introl(Cover base len(or_introl(or_introl Region)))) Region Word Above Apart Out Sys Scope
(reached_trans _ _ _ _ _ _ At Entry) Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in * end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a (memory post_state a) Me Ev Cells Link _ _ post_state _ last0 (reached_trans _ _ _ _ _ _ At Resume) eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(state_frame last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep (n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1419.

Module Qz141a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz11e5 Qz1191 Qz118b Qzd64 Qz8b7 Qzdfe Qze18 Qz621 Qze01 Qzdc8 Qze05 Qz8cc Qzde Qz184 Qz3d2 Qz1c3 Qz44f Qz8f2 Qzd4 Qz54 Qz1c6 Qz5d5 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qzd65 Qze31 Qz13bd Qz13a0 Qze40 Qz118e Qz4a Qze77 Qze11 Qzd0e Qz870 Qz3e4 Qz17c Qzd66 Qzdf7 Qzd5e Qz1c7 Qzd6f Qz662 Qz670 Qzd60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz13be Qz1410 Qz140e Qzcb8 Qz1393.

Import Qz1411 Qz1412 Qz1419 Qz140f Qz11e5 Qz10aa Qz8b1 Qz4e8 Qz450.
Theorem dispatch_keeps_catalog_words input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->has_word sys(strlit "target")target ->
gas_cell s msg 24=Word target ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
reached Qz1e.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time a Field Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(dispatch_catalog_word_prefix input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns
D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)
as(post & last & val & Next & Tail & End & Msg & Code & Gr & Cat & (Slot & Wh) & Ready & Prefix).
pose proof(reached_return_time _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(state_frame t)a=memory s a);rewrite End;change(memory last a=memory s a).
rewrite <-(Prefix a Field).
refine(catalog_words_through_delegation start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
(system_early_catalog_cells pl bo) M (declaration_base _ _ _ D) Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia) _ a Field Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L.
pose proof Prior as((Bs & PlLow & PlEnd & _) & (index & previous_heap & key0 & j & owner & tab & _ & Key0 & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ & _).
destruct(output_storage_key_binding input ctxt s0 k out _ sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key0;injection Key0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(early_system_cells_outside_scratch pl bs (block_key_address bs) bo PlEnd ltac:(lia) ltac:(lia) ltac:(lia) x F)as(Above & Apart).
destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia) ltac:(lia) F)as(base & len & R & W).
exact(delegated_return_keeps_word input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len x
Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W Above Apart ltac:(lia) L Copy).
Qed.
End Qz141a.

Module Qz141b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze5b Qz2e9 Qz328 Qz36d Qz36e Qz771 Qz321 Qze0 Qz4a Qz1c6 Qzddd Qz159 Qz4f Qz1c7 Qz3b4 Qz1da Qz450 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e Qz55 Qz54 Qze50 Qz301 Qze3 Qz5d5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem snapshot_table_heap_frame input ctxt s0 k lower s u hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
globals u=globals s /\table_heap_frame s u hp hp.
Proof.
intros D start U P Site Time Path Ptr Align High.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1e.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
pose proof(path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))as Visits.
split;[exact Gl|constructor].
- exact Ptr.
- unfold heap_ptr_at;now rewrite Gl.
- exact Align.
- exact(conj(N.le_refl _)High).
- now rewrite Gl.
- now rewrite Gl.
- exact(reached_domain _ _ _ _ Visits).
- exact(Qze50.reached_byte_order _ _ _ _ Visits).
- intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in High;lia.
Qed.
End Qz141b.

Module Qz141c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141b Qz321 Qze0 Qz1c6 Qz139c Qzd66 Qz107e Qz118e Qzd65 Qzd64 Qz8b7 Qze40 Qzddd Qz159 Qz3b4 Qz1da Qz23 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e Qz54 Qze3 Qz5d5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem snapshot_launch_owned_catalog input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
globals u=globals s /\
message_tables_owning u bs tx msg fence first owns /\
withdrawal_catalog_before u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(snapshot_table_heap_frame input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl & Frame).
split;[exact Gl|].
exact(owned_catalog_heap_frame s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Gl)).
Qed.
End Qz141c.

Module Qz141d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze64 Qz141c Qz139d Qze5c Qzd78 Qzd65 Qzd66 Qze25 Qz13a0 Qz118e Qz8b7 Qzde Qz3de Qz8b1 Qz321 Qz5d5 Qz55 Qz54 Qz1da Qz1a9 Qze3 Qz23 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem quiet_launch_driver_owned_catalog input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists head last out,
reached process_launch_tail s driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P Site Time Ev Cover Group Catalog Run.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Group)as Narrow.
destruct(launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site Time Ev Narrow Run)as(en & mid & rv & head & last & out & Entry & In & Init & Head & Framed & Drive & End & Tables).
exists head,last,out;split;[exact Head|split;[exact Drive|split;[exact End|]]].
intro Quiet.
destruct(initialized_launch_record input ctxt s0 k lower s child D U P Site Time Ev)
as(rec & Fr & Cur & Floor & Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Entry))as Me.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty")
D (reached_trans _ _ _ _ _ _ Site Entry) ltac:(cbn;auto))as Empty.
assert(Ev':active_child en child)by(change(active_child(state_frame en)child);now rewrite In).
assert(Cur':FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(state_frame en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(Quiet':quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite In).
assert(Group':message_tables_owning en bs tx msg fence first owns).
{ change(message_tables_owning(state_frame en)bs tx msg fence first owns);now rewrite In. }
pose proof(withdrawal_catalog_before_same_frame s en bs pl rows n bo arr tx log buf cell directory floor _ In Catalog)as Before.
pose proof(quiet_start_retains_owned_catalog en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover
Me Empty Ev' Cur' Fr Floor Gap Quiet' Group' Before Init)as After.
exact(@catalog_message_before_at_frame _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence) mid head Framed After).
Qed.
End Qz141d.

Module Qz141e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze5b Qz2e9 Qz328 Qz36d Qz36e Qz771 Qz321 Qze0 Qz4a Qz1c6 Qzddd Qz159 Qz4f Qz1c7 Qz3b4 Qz1da Qz450 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e Qz55 Qz54 Qze50 Qz301 Qze3 Qz5d5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem snapshot_older_words input ctxt s0 k lower s u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
globals u=globals s /\forall a,w2n a<scratchStart ->memory u a=memory s a.
Proof.
intros D start U P Site Time Path.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start s C Site)as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1e.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & E & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key E)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
split;[exact Gl|];intros a Low;rewrite <-Mt;apply Keep;intro Eq;subst a;rewrite frame_slot_offset in Low by lia;lia.
Qed.
End Qz141e.

Module Qz141f.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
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
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdc9 Qze06.
Import Qze11.

Import Qze5b Qzd7f.
Import Qz2c2 Qze63 Qze5c Qzd78 Qz679 Qz321 Qz1da Qz3dd Qz2c4 Qz3de Qzdf7 Qz8b1.
Import Qzde Qz4a Qze77 Qz3c9.
Theorem launch_driver_older_words input ctxt s0 k lower s t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->

evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\state_frame en=state_frame s /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\state_frame head=state_frame mid /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message s child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P Site Time Ev Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U P Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(returning_sequence start_call driver_tail s t _ eq_refl Run)as(next & Call & Tail).
destruct(returning_local_call s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached process_launch_tail s (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:state_frame t=state_frame back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet a Low;change(memory(state_frame head)a=memory s a);change(state_frame head)with(state_frame next);rewrite End.
assert(Empty:empty_word en)by(exact(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty") D (reached_trans _ _ _ _ _ _ Site Ren) ltac:(cbn;auto))).
apply(proj2(quiet_start_table_words en mid child rec rv Ms Empty Ev Cur Fr Gap Quiet Body));split.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I.
destruct(frame_record_room child Fr)as(High & Base);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qz141f.

Module Qz1420.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz141e Qz141f.
Theorem prepared_driver_older_words input ctxt s0 k lower s t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock t ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch head last out,caller_path(before_call "frame_start")process_launch_tail launch prepared s /\
reached prepared s process_launch_tail launch /\reached process_launch_tail launch driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
(quiet_system_message launch child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev Run.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared s) Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(reached_return_time _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(snapshot_older_words input ctxt s0 k lower s launch D U P At ltac:(lia) Path)as(Names & Keep).
assert(Active:active_child launch child)by(unfold active_child;now rewrite Names).
destruct(launch_driver_older_words input ctxt s0 k lower launch launched child D U P (reached_trans _ _ _ _ _ _ At Visit) ltac:(lia) Active Actual)
as(en & mid & rv & head & last & out & Entry & In & Init & Head & From & Drive & End & Saved).
exists launch,head,last,out;split;[exact Path|split;[exact Visit|split;[exact Head|split;[exact Drive|split;[exact(eq_trans Frame End)|]]]]].
intros Q a Bound;exact(eq_trans(Saved Q a Bound)(Keep a Bound)).
Qed.
End Qz1420.

Module Qz1421.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qz8c Qzd4 Qz3b9 Qz60e Qz6f6.
Open Scope N_scope.
Lemma singleton_reflected_weight {F}(s:state 64 F) child rec:
singleton_root s child rec ->reflected_potential 1 s=Some(cell_nat s child 64+cell_nat s child 192+1+runnable_bit s child rec).
Proof.
intros(E & C & K);assert(Ch:spill_chain s child rec [(child,rec)])by(now constructor).
unfold reflected_potential,active_pointer;rewrite E,C;cbn [ValWord];rewrite(read_frames_complete _ _ _ _ Ch 1 ltac:(reflexivity));cbn [option_map];rewrite metered_value_eq;cbn[chain_weight List.fold_right];unfold frame_weight;cbn;now rewrite N.add_0_r.
Qed.
Lemma singleton_paid_debit {F}(s t:state 64 F)child rec initial fee:
singleton_root t child rec ->gas_cell s child 64=panSem.Word(n2w initial) ->initial<dimword 64 ->
gas_cell s child 192=panSem.Word(n2w 0) ->cell_nat t child 64+fee=cell_nat s child 64 ->
gas_cell t child 192=gas_cell s child 192 ->
exists value,reflected_potential 1 t=Some value /\initial+1<=value+fee<=initial+2.
Proof.
intros Root R Fit S Paid Spill;
pose proof(singleton_reflected_weight t child rec Root)as Pot;rewrite Pot;eexists;split;[reflexivity|].
unfold cell_nat in *;rewrite R,w2n_n2w,N.mod_small in Paid by exact Fit;rewrite Spill,S;change(w2n(n2w 0:word 64))with 0.
unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
End Qz1421.

Module Qz1422.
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
Import Qz60e Qz717 Qz611.
Import Qz4e8 Qz771 Qz5d5 Qz6f8.
Import Qze63 Qzd78 Qz1421 Qz328 Qz2e9 Qz321 Qze0 Qz1c6 Qzde Qz4a Qz3d2 Qz3b9 Qz3c3 Qz6f6.
Import Qzabc.
Import Parameters.
Lemma snapshot_system_recipient_quiet {F}(post launch:state 64 F) child rec msg target:
code post=guest_table ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->
caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
gas_cell post child 112=panSem.Word msg ->gas_cell post msg 136=panSem.Word(n2w 0) ->
(gas_cell post msg 168=panSem.Word(n2w 1) \/(gas_cell post msg 104=panSem.Word target /\ (memory launch target=memory post target ->installed_index_miss launch target))) ->quiet_system_message launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data);destruct(snapshot_effect _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply frame_slot_offset;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->gas_cell launch msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;apply Heap;rewrite frame_slot_offset by lia;lia. }
assert(L:gas_cell launch child 112=panSem.Word msg).
{ unfold gas_cell;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia]. }
destruct Choices as[Dis|(Code & Test)].
- destruct(gas_cell launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qz1422.

Module Qz1423.
Import Qz8b8 Qz54 Qz150 Qze7.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qz450 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzd40 Qzd3d Qz1c5 Qz362 Qz40 Qz4d Qzd29 Qzd41 Qz1c3 Qzc47 Qzb1d Qze0 Qzd4.
Import extra.
Import Qz13fb Qzabc.
Theorem system_output_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists out (si pl bs hp:word 64),allocated_through(w2n hp)(globals out) /\sponge_block_table out hp /\reached Qz1e.entry_call start output_init out /\reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys /\
w2n sponge_frontier<=w2n ptr /\w2n ptr+16<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hp /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory out ptr ->installed_index_miss probe ptr).
Proof.
intros D start Root Target Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_execute_suffix_operand input ctxt s0 k sys lower ptr D Root Target Cut Prior Saved)
as(s & si & pl & bs & hdr & Floor & T & Visit & Next & Si & Front & PtrSi & Gap & PlHi & BsHi & Bs & Test).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with has_word ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:has_word entry(strlit "si")si)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached Qz1e.entry_call start block_body entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p1 & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p2 & u2 & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?out _ _=>exists out,si,pl,bs,hdr end;split;[exact Floor|split;[exact T|split;[eapply reached_child;[eapply reached_child;[exact At|exact E1]|exact E2]|split;[exact R2|]]]].
split;[exact Front|split;[exact PtrSi|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|split;[exact Bs|exact Test]]]]]].
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz1423.

Module Qz1424.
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
Import Qzd42 Qzd44 Qzd41.
Import Qz1bf Qza1 Qz1c1 Qz2f5 Qz4a Qz4f Qzc5e Qz184.
Import alignment.
Import Qzcb9.


Import Qzc0b Qz8f2.
Import Qz1423 Qzabc.
Theorem system_cleared_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists t (hdr bo hp fp sp bs:word 64),reached Qz1e.entry_call start output_tail t /\reached output_tail t (function_body guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\sponge_block_table t hdr /\w2n ptr+16<=w2n bs /\w2n bs<=w2n hdr /\w2n sponge_frontier<=w2n ptr /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory t ptr ->installed_index_miss probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(system_output_operand input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)
as(s & si & pl & bs & hdr & Floor & T & At & R2 & Front & PtrSi & Gap & PlHi & Below & Bs & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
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
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
destruct(initialized_output_prefix_frame _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep) end.
eexists t,hdr,bo,_,fp,sp,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|].
split;[exact R4|split;[exact Bo|split;[exact Low|split;[exact Room|split;[exact Pa|split;[exact Oa|split;[exact Tab|split;[lia|split;[exact Below|split;[exact Front|]]]]]]]]]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq;apply Keep;lia.
Qed.
End Qz1424.

Module Qz1425.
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
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzc0b Qz8f2.
Import Qz1424 Qzabc.
Theorem system_beacon_operand input ctxt s0 k sys lower ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->has_word sys(strlit "target")ptr ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b,reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory b ptr ->installed_index_miss probe ptr).
Proof.
intros D start Sys Target Cut Prior Saved;destruct(system_cleared_operand input ctxt s0 k sys lower ptr D Sys Target Cut Prior Saved)
as(s & hdr & bo & hp & fp & sp & bs & At & From & Bo & Low & Room & P & O & Tab & Before & Below & Front & Test).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Kept))) H)as(Builder & lo & Limit & Pt & Bt & Kt) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of End with reached _ ?t _ _=>exists t end;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|split;[exact End|]].
intros q probe ProbeAt Eq;apply(Test q probe ProbeAt);rewrite Eq,Kt,Keep;try reflexivity;lia.
Qed.
End Qz1425.

Module Qz1426.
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
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzc0b Qz8f2.
Import Qz1424 Qzabc.
Import Qz1400 Qz1425 Qzcc3 Qzcc1 Qz54.
Theorem first_beacon_operand_frame input ctxt s0 k first lower ptr b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction) first ->
state_frame first=state_frame b ->has_word first(strlit "target")ptr ->lower<=clock first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall q probe,reached Qz1e.entry_call start q probe ->memory probe ptr=memory first ptr ->installed_index_miss probe ptr.
Proof.
intros D start At Hit Frame Target Cut Prior Saved.
destruct(system_beacon_operand input ctxt s0 k first lower ptr D (reached_trans _ _ _ _ _ _ At Hit) Target Cut Prior Saved)
as(other & Other & Rest & Word).
assert(other=b)by(exact(unique_beacon_call_state start other b (evaluate_decls_functions _ guestAst s0 D) Other At));subst other.
intros q probe Reach Eq;apply(Word q probe Reach);rewrite Eq;exact(f_equal(fun st:state 64 _=>memory st ptr)Frame).
Qed.
End Qz1426.

Module Qz1427.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b5.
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
Import Qz13a1 Qzd66 Qzd62 Qz13b0 Qz1397 Qz1393 Qz118b Qzd65 Qzd64 Qz8b7 Qzd75 Qzdbf Qzdbd Qzdfe Qzdf7 Qzdfc Qz5ff Qz3b7 Qz382 Qz1da Qz4a2 Qz5c0 Qz3b5 Qzbfc Qz150 Qz44f Qz1c3 Qz5d5 Qz1c6 Qz54 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz23 Qz450 Qzd4 Qzddd Qz4a Qzef Qz8b8 Qz118e Qz184.
Import Qz13ac.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Theorem preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,state_frame mid=state_frame tailfin /\state_frame before=state_frame returned /\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:gas_cell after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target /\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr & Low & High & To & _);rewrite TargetAtChild in To;injection To as <-;auto. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop;split;[exact JournalName|].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(system_prepare_dispatch_with_outcome after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised & dispatch & ended & val & finish & (Dispatch & Eval & End & Journal & Ev & Field & Recipients & W & Group & Gr & Catalog & FirstDispatch & FinishChild & JournalStable & (depth & Prep & Depth & DepthData & DepthDispatch & DispatchFrame)) & RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(prepared_owned_catalog_after_child after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip (proj1(proj2 Layout)) Ma eq_refl eq_refl Wa Ca)
as(launch & AtLaunch & LaunchRun & ActiveChild & Tables & Bound & Memory).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & Flag & _).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->dispatch_order dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(reached_return_time _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(opened_slot_order_at_dispatch start after depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))
ltac:(lia) Layout Depth DepthData DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168 (N.le_refl _))as SlotOrder.
destruct(system_dispatch_recipient_owned_catalog input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out (reached_trans _ _ _ _ _ _ After Dispatch) Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout) Ev Field Recipients W SlotOrder Order ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog (FirstDispatch(FirstChild First)) U P Eval DispatchTime)
as(post & end_ & code_value & Post & Continue & Return & Message & Code & New & NewCatalog & FirstPost & HandlePost & WarmPost).
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
pose proof(dispatch_catalog_through_delegation_copy post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message (proj1 Layout) HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(normal_system_dispatch_owned_catalog input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia) ltac:(lia) Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut) DispatchTime (proj1 Layout) Ev Field Eval Return Cover Copy)as(Tables & Final).
assert(TablesFinish:message_tables_owning finish bs tx msg fence first owns).
{ change(message_tables_owning(state_frame finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(withdrawal_catalog_before_same_frame ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(state_frame finish));rewrite End;exact(mapped_preserved _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain & _ & Byte & _).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(state_frame finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(reached_domain _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(state_frame finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(Qz7ca.reached_byte_order _ _ _ _ Dispatch). }
destruct(prepared_owned_catalog_after_child after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch & AtLaunch & LaunchRun & ActiveChild & LaunchTables & LaunchCatalog & Memory).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md (proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(narrow_message_tables dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:leaf_table_slot dispatch child 112 msg).
{ split;[exact(scalar_frame_access dispatch child 112 Md (proj1 Layout) ltac:(lia) eq_refl)|exact Field]. }
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval)
as(ChildPtr & Transfer & CodeField).
assert(SameOperand:gas_cell dispatch msg 104=gas_cell after msg 24).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & _).
unfold gas_cell in *.
rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr & _ & _ & _ & _ & _ & Flag & _).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite <-SameOperand]]. }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:gas_cell dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first target D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval Target DispatchTarget)as Operand.
unfold gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intro Exn;subst raised.
destruct(exceptional_delegation_owned_catalog post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as(Tables & Bound).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler & done_ & H & HandlerFrame & Handler & EndTail & Names & Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:message_tables_owning handler bs tx msg fence first owns).
{ change(message_tables_owning(state_frame handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(withdrawal_catalog_before_same_frame end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:active_child handler child)
by(change(active_child(state_frame handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(reached_return_time _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(matched_handler_owned_catalog start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child) owns Cover M (declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout) HandlerChild HandlerMsg (Snap JournalStable) HandlerGroup HandlerCatalog Handler)
as(AfterHandler & AfterCatalog).
split.
- change(message_tables_owning(state_frame tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- exact(withdrawal_catalog_before_same_frame done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog). }
exists raised,dispatch,ended,val,finish,post,end_,code_value;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj Copy(conj Finished Exceptional)).
Qed.
End Qz1427.

Module Qz1428.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13b5.
Import Qz1427.
Theorem returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
catalog_message_before bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
destruct(preparation_catalog_from_process input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result) & Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop.
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj _ Cases))))))))))))))).
intro Layout.
destruct(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell dir msg fence first floor _ (w2n fence) tailfin mid Mid Layout)as(Tables & Catalog).
exact(catalog_message_before_at_frame bs pl rows n bo arr tx log buf cell dir msg fence first floor _ (w2n fence) returned before Frame(Result Tables Catalog)).
Qed.
End Qz1428.

Module Qz1429.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import Qz13d3 Qz32b Qz329 Qz318 Qz31f Qz32a Qz1e Qz1da Qz5 Qz3 Qz81 Qze1.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Example system_prepared_parent_ok:excludes_site(disallowed_parent prepared_mark(immediate_mark prepared_mark))(fun _=>true)body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_system_preparation_succeeded {F}(sys entry ready:state 64 F):
code sys=guest_table ->reached body sys preparation entry ->reached body sys prepared ready ->
evaluate(preparation,entry)=(None,ready).
Proof.
intros C At Next.
destruct(proj1 preparation_origins)as((D & T) & Only & _).
destruct(reached_incoming prepared_mark _ _ D T body sys ready prepared C system_prepared_parent_ok eq_refl Next eq_refl)
as(p & u & Parent & Child & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C Parent Matched)as In.
assert(G:guest_sites(immediate_mark prepared_mark)body=[after_open_site]).
{ change(guest_sites(immediate_mark prepared_mark)Qz1e.entry_call=[after_open_site]);exact Only. }
rewrite G in In;destruct In as[<-|[]].
assert(H:reached body sys preparation u)by(eapply reached_child;[exact Parent|apply seq_left_run]).
assert(entry=u)by(exact(unique_system_preparation sys entry u C At H));subst entry.
unfold after_open_site in Child;inversion Child;subst;assumption.
Qed.
End Qz1429.

Module Qz142a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz141e Qz141f.
Import Qz1420 Qz1422 Qze5c Qz1426 Qz5ff Qz31b Qzcb8 Qz1 Qze77 Qzde Qz8b1 Qzd4 Qz450.
Theorem first_beacon_prepared_driver_words input ctxt s0 k b sys s t child lower msg target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys ->
state_frame sys=state_frame b ->has_word sys(strlit "target")target ->
reached (function_body guestFn_process_unchecked_system_transaction)sys prepared s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock t ->active_child s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
gas_cell s child 112=Word msg ->gas_cell s msg 136=Word(n2w 0) ->
(gas_cell s msg 168=Word(n2w 1) \/gas_cell s msg 104=Word target) ->
(gas_cell s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->
w2n msg+176<=scratchStart ->w2n target<scratchStart ->
exists head last rv,reached prepared s driver head /\evaluate(driver,head)=(Some(panSem.Return rv),last) /\
state_frame t=state_frame last /\(exists u,caller_path(before_call "frame_start")process_launch_tail u prepared s /\quiet_system_message u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Beacon Enter Frame Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Beacon Enter)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(prepared_driver_older_words input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)
as(launch & head & last & rv & Path & Visit & At & Drive & End & Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(snapshot_older_words input ctxt s0 k lower s launch D Un Pn Root ltac:(lia) Path)as(Names & _).
assert(A:active_child launch child)by(unfold active_child;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(reached_return_time _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(process_launch_tail,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia) A)as(rec & Fr & Cur & Floor & Gap).
rewrite Names in Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:quiet_system_message launch child).
{ refine(snapshot_system_recipient_quiet s launch child rec msg target (path_code _ _ C _ _ Root) Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(first_beacon_operand_frame input ctxt s0 k sys lower target b D Beacon Enter Frame Target
ltac:(pose proof(path_clock_bound _ _ _ _ Scope);lia) U P process_launch_tail launch Lroot (eq_trans Held Saved)). }
destruct(frame_record_room child Fr)as(H & _);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj (ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qz142a.

Module Qz142b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem prepared_owned_catalog_driver input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock t ->active_child s child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->
exists launch launched head last out,
reached prepared s process_launch_tail launch /\
caller_path(before_call "frame_start") process_launch_tail launch prepared s /\
globals launch=globals s /\lower<=clock launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
state_frame t=state_frame last /\
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
active_child launch child /\message_tables_owning launch bs tx msg fence first owns /\
(quiet_system_message launch child ->
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P At Time Ev Cover Group Catalog Run.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared s) Run)
as(launch & launched & Path & Visit & _ & Actual).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Actual)as(z & Back & Frame);rewrite Run in Back;injection Back as <-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(reached_return_time _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(snapshot_launch_owned_catalog input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P At ltac:(lia) Path Cover Group Catalog)as(Names & Tables & Before).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:active_child launch child)by(unfold active_child;now rewrite Names).
destruct(quiet_launch_driver_owned_catalog input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D U P (reached_trans _ _ _ _ _ _ At Visit) ltac:(lia) Active Cover Tables Before Actual)
as(head & last & out & Head & Drive & End & Preserve).
exists launch,launched,head,last,out;split;[exact Visit|split;[exact Path|split;[exact Names|split;[exact LaunchTime|]]]].
exact(conj Actual(conj(eq_trans Frame End)(conj Head(conj Drive(conj Active(conj Tables Preserve)))))).
Qed.
End Qz142b.

Module Qz142c.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Qze0 Qz81.
Local Opaque evaluate.

Lemma caller_path_deterministic {F} mark target (x y:state 64 F) p s:
caller_path mark target x p s ->caller_path mark target y p s ->x=y.
Proof.
intros Path;revert y.
induction Path as[Hit|k sh e q s v Miss Arg Shape Next IH|a b s mid Miss Prefix Next IH|
k sh f args q s pc ls rt v mid Miss Entry Body Binding ReturnShape Next IH];
intros y Other;inversion Other;subst;try congruence.
- match goal with K:caller_path mark target y q (set_var k ?w s) |- _ =>
assert(w=v)by congruence;subst;exact(IH y K)
end.
- match goal with K:caller_path mark target y b ?end_ |- _ =>
assert(end_=mid)by congruence;subst;exact(IH y K)
end.
- destruct Entry as(vs & Args & Lookup & Clock).
match goal with E:entry_call s f args ?pc' ?ls' ?rt' |- _ =>
destruct E as(vs' & Args' & Lookup' & Clock');
assert(vs'=vs)by congruence;subst vs';
assert(pc'=pc)by congruence;assert(ls'=ls)by congruence;subst
end.
match goal with K:caller_path mark target y q (set_var k ?w (set_locals (locals s) ?end_)) |- _ =>
assert(w=v)by congruence;assert(end_=mid)by congruence;subst;exact(IH y K)
end.
Qed.
End Qz142c.

Module Qz142d.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1.

Import Qz318 Qz32b.
Import Qz13d0 Qz32a.
Import Qz13d1 Qz1e Qzcc1 Qzcb8 Qz876.
Import Qz13d2.
Import Qz36d Qz1da.
Import Qz13d3 Qz327.
Lemma unique_system_site_outside {F} outside mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p s
(marked_focused mark outside Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside Closed root sys p t C Safe B Live) Hit)).
Qed.
Definition driver_mark(p:prog 64):=match p with Dec k One (panLang.Const _) (Seq (While _ (Dec d One _ (Seq (If _ _ _) _))) _) => bool_decide(k=strlit "go") && bool_decide(d=strlit "done")|_=>false end.
Definition outside_driver:=outside_names(map strlit ["run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++above_system).
Example driver_unique_tables:
forallb(excluded_entry driver_mark outside_driver)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_driver {F}(sys s t:state 64 F):
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_run_frames) s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_run_frames) t ->s=t.
Proof. destruct driver_unique_tables as(A & B & C);exact(unique_system_site_outside outside_driver driver_mark (function_body guestFn_run_frames) sys s t A B C eq_refl). Qed.
End Qz142d.

Module Qz142e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz141e Qz141f.
Import Qz1420 Qz1422 Qze5c Qz1426 Qz5ff Qz31b Qzcb8 Qz1 Qze77 Qzde Qz8b1 Qzd4 Qz450.
Import Qz1428 Qz1429 Qz142a Qz13d3 Qz1393 Qz1c3 Qz382 Qz3b4 Qze5a Qze59 Qze47 Qz13ca Qzd65 Qz159 Qz142b Qz142c Qz142d Qz118e.
Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem actual_beacon_prepared_driver_launch input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qzd62.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(before_call "frame_start")process_launch_tail u prepared ready /\quiet_system_message u child.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(returning_system_catalog_preparation_outcome input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)
as(after & tailfin & opened & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & Journal & At & Tail & Mark & Name & End & Final & Clock & Target & Lo & Hi & Operand & Stable & Geometry & Publish & Cases).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Beacon Enter))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_system_preparation_succeeded sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\active_child launch opened /\
message_tables_owning launch bs tx msg fence first (Qzd62.add_interval
(message_table_regions bs pl rows n bo arr tx log(Qz8b7.BuilderKeyBuffer buf)fence first) packet stop) /\withdrawal_catalog_before launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
dispatch_startup_fields after launch opened msg /\(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_ & _ & _ & Normal)|(raised & dis & en & val & finish & post & end_ & code_value & Outcome & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- destruct Normal as(l & R & E & A & G & Bnd & F & O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_ & _ & l & R & E & A & G & Bnd & F & O);exists l;auto 8. }
destruct Ready as(launch & R & E & A & G & Bnd & (Link & Flag & Code) & O).
assert(ready=launch)by(exact(unique_system_prepared sys ready launch C Scope (reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as <- <-.
pose proof G as(h & os & fs & ws & _ & _ & Max & BsEnd & TxEnd & Gap & MsgEnd & FEnd & _).
change(w2n h<=scratchStart)in Max.
assert(Choices:gas_cell ready msg 168=Word(n2w 1) \/gas_cell ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:gas_cell ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(first_beacon_prepared_driver_words input ctxt s0 k b sys ready t child lower msg target D Beacon Enter Frame Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia) ltac:(lia))
as(head & z & ret & Head & Drive & Back & (launch & Path & Quiet) & Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Enter Scope))as Global.
set(owns:=Qzd62.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in *.
destruct(prepared_owned_catalog_driver input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns
D Un Pn Global Cut Ev (fun b len Own=>or_introl Own) G Bnd Call)as(u & uend & actual & done_ & v & Visit & Pu & Names & Tc & Eval & EndFrame & Site & DR & Ac & Gu & W).
assert(launch=u)by(exact(caller_path_deterministic _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(unique_system_driver sys actual head C (reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End Qz142e.

Module Qz142f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz141d Qz141c Qzd78 Qz118e Qzd65 Qzd66 Qz8b7 Qzde Qz8b1 Qz5d5 Qz321 Qze0 Qzd7f Qze3 Qz54 Qz55 Qz8b8 Qz1da Qz1c6 Qz1a9 Qz5 Qz3 Qze1 Qz81 Qz18 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz141e Qz141f.
Import Qz1420 Qz1422 Qze5c Qz1426 Qz5ff Qz31b Qzcb8 Qz1 Qze77 Qzde Qz8b1 Qzd4 Qz450.
Import Qz1428 Qz1429 Qz142a Qz13d3 Qz1393 Qz1c3 Qz382 Qz3b4 Qze5a Qze59 Qze47 Qz13ca Qzd65 Qz159 Qz142b Qz142c Qz142d Qz118e.
Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz142e.
Theorem actual_beacon_prepared_driver_words input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared ready ->active_child ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
exists head last ret,reached prepared ready driver head /\evaluate(driver,head)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
(exists tx log buf dir floor msg fence first packet stop,
let owns:=Qzd62.add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
message_tables_owning head bs tx msg fence first owns /\withdrawal_catalog_before head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\forall a,w2n a<scratchStart ->memory head a=memory ready a.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(actual_beacon_prepared_driver_launch input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child D Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Ev Call Cut)
as(head & last & ret & Head & Drive & End & Catalog & Words & Launch).
exists head,last,ret;exact(conj Head(conj Drive(conj End(conj Catalog Words)))).
Qed.
End Qz142f.

Module Qz1430.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13d5 Qzdbd Qz44f Qzdf7 Qz8b8.
Import Qz13d6 Qzde Qz13ce Qz8b1 Qze45 Qz36d Qz4f.
Import Qz13d7 Qz31b Qz141a Qz140e Qzcb8 Qz11e5 Qz10aa Qz1401.
Theorem child_catalog_words_from_execution input ctxt s0 k b out sys lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
lower<=clock(snd(evaluate(body,sys))) ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
w2n cell+8<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
system_child_keeps_words sys lower bs pl rows n bo arr cell(system_early_catalog_cells pl bo).
Proof.
intros D start Beacon Pl Out Sys Time Prior Cell U P Prepared.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
refine(system_child_catalog_words_from_dispatch input ctxt s0 k sys lower bs pl rows n bo arr cell _
D Root U P Prepared _).
intros raised s t val child msg tx log buf dir floor fence first target owns Cover Path Run Cut Target Tgt Fr Ev Leaf Slot Link Inputs Handle Order Floor BufLo BufFit Warm Catalog.
pose proof Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Sys)as(owner1 & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Sys Bs Sk)as KeyLow.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(system_payload_witness_geometry input ctxt s0 k b sys _ s pl target lower D Beacon Pl Root Target Tsys U P Path)
as(nib & Nib & Nlow & Sponge & PlLow).
exact(dispatch_keeps_catalog_words input ctxt s0 k b out sys s t raised val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first target owns
D Beacon Pl Target Tgt Prior Out (reached_trans _ _ _ _ _ _ Sys Path) Sys Path Time Fr Ev Link Inputs Handle Slot Order ltac:(lia) ltac:(lia) Cell BufFit KeyEnd ltac:(lia)
Cover Warm Catalog Leaf U P Run Cut).
Qed.
End Qz1430.

Module Qz1431.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b1 Qz13b4 Qz13b6 Qz13be Qz1393 Qz118b Qzd64 Qz8b7 Qzdfe Qz8af Qz3b4 Qz621 Qze01 Qze47 Qze5a Qze59 Qz13c1 Qzd4 Qz3d2 Qz4e8 Qz5ff Qz382 Qz1da Qzdf7 Qz1c3 Qz5d5 Qz1c6 Qz54 Qz8b8 Qz23 Qz1 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz2ac Qze3 Qz13c9 Qz13ca Qz13cb Qz13cf Qz8b1 Qz450 Qz1c7 Qz7ca Qzd65 Qzd66 Qzd62 Qz13a0 Qze25 Qz13c6 Qz118e Qz184 Qze11 Qze44 Qzd0e Qze77 Qz4a.
Import Qz13ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz13d5 Qzdbd Qz44f Qzdf7 Qz8b8.
Import Qz13d6 Qzde Qz13ce Qz8b1 Qze45 Qz36d Qz4f.
Import Qz13d7 Qz31b Qz141a Qz140e Qzcb8 Qz11e5 Qz10aa Qz1401.
Import Qz142f Qz1430 Qze40 Qz1a9 Qz1b3.
Import Qz1394 Qzf0d.
Definition runtime_catalog_message {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):=
runtime_tables_owning s bs tx msg fence first owns /\runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence).


Import Qz1144 Qze98 Qzc08 Qze97.
Lemma reusable_rows_same_frame {F}(s t:state 64 F)hp owns rows:
state_frame t=state_frame s ->reusable_instance_group s hp owns rows ->reusable_instance_group t hp owns rows.
Proof.
intros Frame [All Peers];split;[|exact Peers].
intros r I;destruct(All r I)as((Base & Width & Wide & Content) & Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Wide|]]]|exact Apart].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl
(f_equal (@memaddrs 64 F) Frame)(f_equal (@be 64 F) Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a) Frame).
Qed.
Lemma runtime_catalog_message_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
state_frame t=state_frame s ->
runtime_catalog_message bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_catalog_message bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros Frame [Tables (hp & segments & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads)].
split.
- destruct Tables as(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t h owns _ Frame Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 17 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t hp _ _ Frame Group).
all:try exact(catalog_directory_same_frame s t hp dir segments records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz1431.

Module Qz1432.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Lemma bound_reusable_rows_unique {F}(s:state 64 F)hp top base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s hp r) ->(forall r,List.In r ys ->reusable_instance_ready s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s hp top r peer
(Rx r (or_introl eq_refl))
(Ry peer (or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Theorem runtime_recovers_prior_withdrawal_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
block_payload_words s pl rows n bs ->(exists idx,journal_output_state s bo arr idx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->
aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
w2n arr+128<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->
prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros (hp & os & fs & ws & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds)
(top & parts & records & zones & old & fresh & r & H' & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Payload Journal Log Buf Al Lo End Before KeyEnd.
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
assert(Ident:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(Rold:forall q,List.In q old ->instance_ready s hp q).
{ intros q I;exact(Strong q(in_or_app _ _ _(or_introl I))(or_introl I)). }
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+ split.
* intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(_ & Away).
split;[exact(Rold x I)|intros b k p m R S;exact(Away b k p m (or_introl R) S)].
* intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+ split;[rewrite !map_app in Unique;exact(NoDup_app_remove_r _ _(NoDup_app_remove_r _ _ Unique))|split;[intros b k R;exact(Bounds b k(or_introl(or_introl R)))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes [Prefix|[(-> & ->)|(peer & In & Segment)]] Piece.
* exact(Apart b len p bytes (or_introl Prefix)Piece).
* pose proof(proj2(instance_span s hp r p bytes Ready Piece));right;lia.
* apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+ split.
* intros items Bind All;assert(items=old)by(exact(bound_instance_list_unique s hp hp bs _ items old Bind B All Rold)).
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
* intros q K Q;rewrite Name in K;injection K as Eq.
assert(r=q)by(exact(reusable_address_unique s hp hp r q(fresh_instance_is_reusable s hp r Ready)(fresh_instance_is_reusable s hp q Q)Eq));now subst.
+ destruct Regions as(BlockRegion & _ & Cell & K & S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj BlockRegion(conj Cell(conj K S))))))).
Qed.
End Qz1432.

Module Qz1433.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qzd65.
Import Qz184 Qz44f Qzc06 Qz378 Qzc01 Qz6aa Qzd1f Qzd52 Qzd4f Qzd4 Qz4a Qzdf7.
Import Qz6ac Qz1432 Qz13ac Qz1394 Qze97.
Lemma lookup_mixed_catalog_row {F}(s:state 64 F)bs rows members spec:
List.Forall2(represents_block_row s bs)rows members ->List.In spec rows ->
exists r,List.In r members /\represents_block_row s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item & I & R);exists item;split;[now right|exact R].
Qed.
Theorem runtime_group_journal_read_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp cell dir floor ceiling:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->heap_ptr_at s hp ->
w2n sponge_frontier<=w2n bs ->
(forall b k,journal_output_regions(block_key_address bs)log bo arr b k ->segment_apart b k bs 80) ->
exists tab,owned_block_read_layout s hp bs tab(journal_output_regions(block_key_address bs)log bo arr).
Proof.
intros B(top & parts & records & zones & old & fresh & index & Ptr & D & Bl & Tr & Gr & Strong & Rest) Hp Floor Sep.
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(lookup_mixed_catalog_row s bs _ _ account_index_table Bl (ltac:(apply in_or_app;right;now left)))
as(r & In & Slot & Width & Stride).
change(table_bytes r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(_ & Apart).
pose proof(Strong r(in_or_app _ _ _(or_introl In))(or_introl In))as Ready.
assert(Shape:r=address_table(table_address r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:instance_segments r(table_address r)88)by(left;auto).
pose proof(proj2(instance_span s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(table_address r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(table_address r)88 (or_introl (or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))) Head)as S.
unfold segment_apart in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n sponge_frontier)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(table_address r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(address_instance_as_table s hp (table_address r)(table_arrays_at r)).
- now rewrite <-Shape.
- rewrite <-Shape;intros b k p m R S;exact(Apart b k p m (or_introl(or_intror(or_intror(or_intror(or_introl R))))) S).
Qed.

Theorem reusable_system_catalog_after_return {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx ceiling msg fence first:
system_builder_geometry en bs tx arr buf floor ->
journal_output_state en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k [sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
output_fields t bo(w2n arr+128)[(56,arr);(64,idx)] ->
block_payload_words t pl rows n bs ->
runtime_message_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)msg fence first ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros [Buf Order KeyEnd Base Align High Floor]
(h & key & l & owner & old & H & K & L & Cap & Low & Before & End & Gap & Out & Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as <-;rewrite J in L;injection L as <-.
destruct Read as(B & _ & Sponge & _ & _ & Apart & _);rewrite Bs in B;injection B as <-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(runtime_recovers_prior_withdrawal_catalog t bs pl rows n bo arr tx log buf cell directory floor ceiling msg fence first Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & Bt & _).
destruct(runtime_group_journal_read_layout t bs pl rows n bo arr tx log buf hp cell directory floor ceiling Bt Scan Hp Sponge Apart)as(tab & R).
exists idx,hp,(block_key_address bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End Qz1433.

Module Qz1434.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz628 Qzf0d Qz1433 Qzef2 Qzc0c Qz8c5 Qz6a5 Qzc08 Qz184 Qze3 Qz54 Qz18 Qz3 Qz5 Qze1 Qz81 Qz1 Qz4f Qzd4 Qz159 Qze97.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem runtime_builder_write_counts {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
exists hp account storage ac sc,heap_ptr_at s hp /\
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
leaf_table_slot s tx 16(table_address account) /\leaf_table_slot s tx 32(table_address storage) /\
reusable_instance_ready s hp account /\reusable_instance_ready s hp storage /\
leaf_table_slot s(table_address account)24 ac /\leaf_table_slot s(table_address storage)24 sc.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Bind & _ & G & _).
destruct(lookup_mixed_catalog_row s tx _ _ (Build_record_table 16 20 24 32) Bind ltac:(cbn[tx_rows List.In];tauto))as(a & Ia & SlotA & _).
destruct(lookup_mixed_catalog_row s tx _ _ (Build_record_table 32 20 24 8) Bind ltac:(cbn[tx_rows List.In];tauto))as(d & Id & SlotD & _).
assert(Ready:forall r,List.In r fresh ->reusable_instance_ready s hp r).
{ intros r I;apply(proj1(proj1 G r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
exists hp,a,d;eexists;eexists;exact(conj Ptr(conj Ts(conj SlotA(conj SlotD(conj(Ready a Ia)(conj(Ready d Id)
(conj(ready_count_word s hp a(Ready a Ia))(ready_count_word s hp d(Ready d Id))))))))).
Qed.
End Qz1434.

Module Qz1435.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition growing_runtime_catalog {F} bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes(s:state 64 F):=
runtime_tables_owning s bs tx msg fence first owns /\runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Lemma growing_runtime_catalog_frame {F}(s t:state 64 F) bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes:
state_frame t=state_frame s ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes t.
Proof.
intros Frame [Tables (hp & segments & records & zones & old & fresh & index & Ptr & Dir & Block & Tx & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & DirAway & IndexAway)].
split.
- destruct Tables as(h & os & fs & ws & H & A & Max & Bs & TxBound & Fence & Msg & Top & B & T & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t h owns _ Frame Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,segments,records,zones,old,fresh,index.
do 18 (split;[shelve|]). Unshelve. all:try assumption.
all:try exact(reusable_rows_same_frame s t hp _ _ Frame Group).
all:try exact(catalog_directory_same_frame s t hp dir segments records zones Frame Dir).
all:try(intros b len Piece;apply DirAway;eapply directory_read_piece_origin;[exact Dir|intros p k Q a V;exact(f_equal(fun st=>memory st a)Frame)|exact Piece]).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz1435.

Module Qz1436.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qz10ee Qz662 Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz1e.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:List.NoDup(map table_address(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition group_union_state_with_origin (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
instance_group s h owns(pre++replace_arrays dst a::post) /\
(replace_arrays dst a=dst \/ w2n hp<=w2n(array_keys a)) /\
forall b n x,other_segments owns(pre++post)b n ->contained_word b n x ->memory s x=memory start x.
Lemma group_union_setter_with_origin s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->group_union_state_with_origin(state_frame s) ->group_union_state_with_origin(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Group & Origin & Same).
change(instance_group s h owns(pre++replace_arrays dst a::post))in Group.
assert(Inside:List.In src(pre++replace_arrays dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
assert(ND:List.NoDup(map table_address(pre++replace_arrays dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
assert(Older:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h).
{ intros b n O;specialize(Bounds b n O);lia. }
assert(KeyWords:forall x,query_words key(table_bytes(replace_arrays dst a))x ->
exists b n,other_segments owns(pre++post)b n /\contained_word b n x).
{ change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width.
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell]. }
assert(KeyFit:w2n key+table_bytes(replace_arrays dst a)<=dimword 64).
{ change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit. }
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(set_group_member s t h owns pre (replace_arrays dst a)post key value rv Group ND Older KeyWords KeyFit
H A Hi Ms T K V Run)as(stop & new & P & Al & Span & Kept & Keep).
pose proof(group_member_array_origin s t h stop owns pre (replace_arrays dst a)post new key value rv
Group ND Older KeyWords KeyFit H A Hi Ms T K V Run Kept)as Provenance.
change(replace_arrays dst new=replace_arrays dst a \/w2n h<=w2n(array_keys new))in Provenance.
assert(NewOrigin:replace_arrays dst new=dst \/w2n hp<=w2n(array_keys new)).
{ destruct Provenance as[Unchanged|Fresh];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite Unchanged|].
right;apply(f_equal table_arrays_at)in Unchanged;change(new=a)in Unchanged;now rewrite Unchanged. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|split;[exact NewOrigin|]]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem group_union_returns_with_origin t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_group start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->group_union_state_with_origin t.
Proof.
intros H A Hi G Run;apply(union_iteration_return start group_union_state_with_origin (path_code _ _ (proj1 M) _ _ Root) group_union_setter_with_origin t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|split;[left;destruct dst;reflexivity|intros;reflexivity]]]]].
Qed.
End Union.
End Qz1436.

Module Qz1437.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_names:=Eval vm_compute in call_closure 5000 [] [strlit "htab_union_into"].
Definition union_member(f:funname):=existsb(fun g=>bool_decide(g=f))union_names.
Example direct_union_globals:forallb(fun key=>forallb(Qz17c.entry_ok key union_member)(functions guestAst) &&
keeps_key key union_member union_body)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma direct_union_global_frame {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
forall key,List.In key [strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key In;pose proof direct_union_globals as All;rewrite forallb_forall in All;specialize(All key In).
apply Bool.andb_true_iff in All as[Closed Stable];exact(run_keeps_key _ _ Closed (_,s) C Stable _ _ Run).
Qed.

Theorem active_group_union {F}(initial s t:state 64 F) bs pl rows n bo arr tx log builder br tr dst src ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached Qz1e.entry_call initial union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\
forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros owns M At (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Bin Tin Sizes D S Dst Src Run.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in Group,Unique.
destruct(group_union_returns initial s hp owns pre item (post++fresh) other M At ltac:(congruence) ltac:(congruence) Peer
ltac:(congruence) Unique Bounds t ret H Al Limit Group Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Counts:forall off tab,List.In off(map record_offset tx_rows) ->gas_cell s tx off=Word tab ->gas_cell t tab 24=gas_cell s tab 24).
{ intros off tab I Field;apply in_map_iff in I as(spec & <- & Member).
destruct(row_binding_member s tx _ _ spec Tx Member)as(xs & peer & ys & Seq & ((_ & Slot) & _)).
rewrite Field in Slot;injection Slot as Eq;subst tab.
assert(In:List.In peer(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite Seq;apply in_elt).
assert(Seg:instance_segments peer(table_address peer)88)by(left;auto).
assert(Inside:List.In peer(pre++item::(post++fresh)))by(apply in_or_app;right;right;apply in_or_app;right;rewrite Seq;apply in_elt).
pose proof(proj2(instance_span s hp peer _ _ (proj1(proj1 Group peer Inside)) Seg))as B.
unfold gas_cell;apply(Keep (table_address peer)88);[right;exists peer;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact(conj W Counts)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(direct_union_global_frame s t ret(path_code _ _ (proj1 M) _ _ At) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item (post++fresh) a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qz1437.

Module Qz1438.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_union_into).

Example union_preserves_directory_name:
forallb(Qz17c.entry_ok (strlit "bal_accounts") union_member)(functions guestAst)=true /\
keeps_key (strlit "bal_accounts") union_member body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem group_union_preserves_directory {F}(initial s t:state 64 F)hp owns pre dst post src directory segments records zones rv:
mapped initial ->reached Qz1e.entry_call initial body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(pre++post) ->table_bytes src=table_bytes dst ->List.NoDup(map table_address(pre++dst::post)) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp owns(pre++dst::post) ->
(forall r,List.In r(pre++dst::post) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_group t top owns(pre++replace_arrays dst arrays::post) /\
(forall r,List.In r(pre++replace_arrays dst arrays::post) ->catalog_separates_table more records zones r) /\
(forall b len a,other_segments owns(pre++post)b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:instance_group s hp protected(pre++dst::post)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(group_union_returns_with_origin initial s hp protected pre dst post src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit WithDirectory Run)as(top & arrays & Ptr & A & Span & Final & Origin & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name) _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[|split]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r In;pose proof(proj1(proj1 Final r In))as Ready.
apply in_app_or in In as[Earlier|[<-|Later]].
* exact(catalog_relocated_table s t hp top directory segments records zones r r Dir
(Sep r(in_or_app _ _ _ (or_introl Earlier)))Ready eq_refl (or_introl eq_refl)).
* exact(catalog_relocated_table s t hp top directory segments records zones dst (replace_arrays dst arrays)Dir
(Sep dst ltac:(apply in_or_app;right;left;reflexivity))Ready eq_refl Origin).
* exact(catalog_relocated_table s t hp top directory segments records zones r r Dir
(Sep r ltac:(apply in_or_app;right;right;exact Later))Ready eq_refl (or_introl eq_refl)).
+ intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1438.

Module Qz1439.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc08 Qze97 Qze98 Qzc06 Qz10ed Qzc07 Qz10e4 Qze99 Qz662 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Open Scope N_scope.
Theorem insert_block_row_with_reusable_peers {F}(s t:state 64 F)hp owns r rows key value ret:
instance_ready s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\instance_ready t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Base & Width & Wide & Rep)(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
destruct(insert_table_contents s t hp (table_address r)(table_bytes r)(table_stride r)(table_lanes r)(table_arrays_at r)(other_segments owns rows) key value ret
Rep (proj1(apart_as_segments _ _)Full) Safe Query Fit H Ah Hi Base Width eq_refl M T K V Run)as(stop & a & P & Al & Span & New & S & Frame).
set(fresh:=replace_arrays r a).
assert(Apart:apart_from(other_segments owns rows)fresh)by(apply(proj2(apart_as_segments _ _));exact S).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Strong:instance_ready t stop fresh)by(exact(conj Base(conj Width(conj Wide New)))).
pose proof(setter_array_origin s t hp stop r fresh (other_segments owns rows) key value ret (conj Base(conj Width(conj Wide Rep))) Strong eq_refl Full Safe Query Fit H Ah Hi M T K V Run)as Origin.
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(fresh_instance_is_reusable t stop fresh Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qz1439.

Module Qz143a.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Parameters.
Import Qz674 Qz673 Qze97 Qze96 Qzc08 Qz189 Qz662 Qz150 Qz184 Qz4a Qz4f Qz153 Qz670 Qzc06 Qzd4 Qz1.
Open Scope N_scope.
Theorem ordered_source_view {F} (s:state 64 F) src keys nodes ord size stride lanes cap pos
(owns:word 64 -> N ->Prop):
insertion_table_layout s src keys nodes ord pos size stride cap ->
(forall i,w2n i<w2n pos ->exists leaf,memory s(order_slot ord i)=Word leaf /\w2n leaf<=cap) ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys ((cap+1)*stride) ->owns ord ((cap+1)*8) ->
source_view src size owns s.
Proof.
intros Lay Rows Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
change(w2n heap_limit) with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s src off v ->leaf_table_slot t src off v).
{ intros off v B [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same src 88 _ Header);[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In) as(leaf & Read & Valid).
exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord ((cap+1)*8) _ OrdArray);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i) at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by
(change(dimword 64) with 18446744073709551616;lia);lia.
- destruct(row_query_segment keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64) with 18446744073709551616;lia)) as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.

Theorem reusable_group_member_source_view {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->source_view(table_address r)(table_bytes r)(instance_segments r)s.
Proof.
destruct r as[src size lanes [ks ns ord half]].
intros(_ & _ & _ & _ & Al & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & Nx & Live & Shape).
apply(ordered_source_view s src ks ns ord size (8*lanes) lanes (2*half) pos _ Lay);[|exact Al|reflexivity|left;auto|right;left;auto|right;right;right;auto].
intros i I;destruct Shape as[(-> & _)|(_ & root & tag & Index & _)].
- change(w2n i<0)in I;lia.
- destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows i I)as(leaf & Read & L);exists leaf;split;[exact Read|exact(N.le_trans _ _ _ (N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))].
Qed.
End Qz143a.

Module Qz143b.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached Qz1e.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")(table_address src).
Hypothesis Dst:has_word start(strlit "dst")(table_address dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:table_bytes src=table_bytes dst.
Hypothesis Unique:forall q,List.In q rows ->table_address dst<>table_address q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.

Definition block_union_state (s:state 64 F):=exists h a,
heap_ptr_at s h /\aligned 3 h /\w2n hp<=w2n h<=w2n heap_limit /\
(replace_arrays dst a=dst \/w2n hp<=w2n(array_keys a)) /\instance_ready s h (replace_arrays dst a) /\reusable_instance_group s h owns(replace_arrays dst a::rows) /\
forall b n x,other_segments owns rows b n ->contained_word b n x ->memory s x=memory start x.
Lemma block_union_setter s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->block_union_state(state_frame s) ->block_union_state(state_frame t).
Proof.
intros At Run (h & a & H & A & (Low & Hi) & Origin & Strong & Group & Same).
apply(reusable_rows_same_frame (state_frame s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src (or_intror Peer)))as Ready.
pose proof(reusable_group_member_source_view s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(classified_union_operands initial start s (table_address src)(table_address dst) _ (proj1 M) Root Src Dst At Rows)
as(key & value & T & K & V & Fit & Query).
destruct(insert_block_row_with_reusable_peers s t h owns (replace_arrays dst a)rows key value rv Strong Group Unique
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;
intros x Q;destruct(Query x Q)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(table_bytes(replace_arrays dst a))with(table_bytes dst);rewrite <-Width;exact Fit)
H A Hi (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At)) T K V Run)as(stop & new & P & Al & Span & Provenance & NewReady & Kept & Keep).
assert(NewOrigin:replace_arrays dst new=dst \/w2n hp<=w2n(array_keys new)).
{ change(replace_arrays dst new=replace_arrays dst a \/w2n h<=w2n(array_keys new))in Provenance.
destruct Provenance as[E|Above];[|right;lia].
destruct Origin as[Old|Above];[left;now rewrite E|right;apply(f_equal table_arrays_at)in E;change(new=a)in E;now rewrite E]. }
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact NewOrigin|split;[exact NewReady|split;[|]]]]]].
- exact(reusable_rows_same_frame t (state_frame t)stop owns _ eq_refl Kept).
-
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem block_union_returns t rv:
heap_ptr_at start hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready start hp dst ->reusable_instance_group start hp owns(dst::rows) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->block_union_state t.
Proof.
intros H A Hi Strong G Run.
assert(Seed:block_union_state(state_frame start)).
{ exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(reusable_rows_same_frame start (state_frame start) hp owns _ eq_refl G). }
destruct(union_iteration_return start block_union_state (path_code _ _ (proj1 M) _ _ Root) block_union_setter t rv Run Seed)
as(top & arr & Ptr & Al & Span & Origin & Ready & Group & Same).
exists top,arr;exact(conj Ptr(conj Al(conj Span(conj Origin(conj Ready(conj(reusable_rows_same_frame (state_frame t)t top owns _ eq_refl Group)Same)))))).
Qed.
End Union.
End Qz143b.

Module Qz143c.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Lemma reusable_rows_by_membership {F}(s:state 64 F)hp owns (xs ys:list table_instance):
(forall r,List.In r ys ->List.In r xs) ->reusable_instance_group s hp owns xs ->reusable_instance_group s hp owns ys.
Proof.
intros Included (Rows & Pairs);split;[intros r I;exact(Rows r(Included r I))|].
intros r q Ir Iq Ne;exact(Pairs r q(Included r Ir)(Included q Iq)Ne).
Qed.
Theorem mixed_ordered_union {F}(initial s t:state 64 F)hp owns pre dst post src rv:
mapped initial ->reached Qz1e.entry_call initial union_body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src(pre++post) ->table_bytes src=table_bytes dst ->List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(union_body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
instance_ready t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M R S D Src Width ND Bounds H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(block_union_returns initial s hp owns dst (pre++post) src M R S D Src Width Ne Bounds t rv H Al Max Ready Group Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz143c.

Module Qz143d.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Theorem bound_block_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz1e.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros owns M At (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin Tin Width D S ArgD ArgS Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & source & after & Fresh & ((_ & Sptr) & Sw & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
destruct(mixed_ordered_union initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)
Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(direct_union_global_frame s t ret(path_code _ _ (proj1 M) _ _ At) Run)as Gl.
exists top,(pre++replace_arrays target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[left;left;left;left;auto|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[left;left;right;auto|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[left;right;auto|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++replace_arrays target arrays::post)++fresh)++warm=pre++replace_arrays target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz143d.

Module Qz143e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_union_into).

Import Qz1438 Qz143b Qze97.
Theorem mixed_union_preserves_directory {F}(initial s t:state 64 F)hp owns dst rows src directory segments records zones rv:
mapped initial ->reached Qz1e.entry_call initial body s ->
has_word s(strlit "src")(table_address src) ->has_word s(strlit "dst")(table_address dst) ->
List.In src rows ->table_bytes src=table_bytes dst ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_ready s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_ready t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M At ArgS ArgD Peer Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(block_union_returns initial s hp protected dst rows src M At ArgS ArgD Peer Width ND Fit t rv
(proj1 Dir)Align Limit Strong WithDirectory Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 union_preserves_directory_name)(body,s)(proj1 Ms)
(proj2 union_preserves_directory_name) _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_table s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))NewStrong eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz143e.

Module Qz143f.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Example union_preserves_builder_index:
forallb(Qz17c.entry_ok (builder_index_name false) union_member)(functions guestAst)=true /\
keeps_key (builder_index_name false) union_member union_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem indexed_catalog_group_union {F}(initial s t:state 64 F)hp bs pl rows n bo arr tx log builder buf br tr dst src ret
directory segments records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
mapped initial ->reached Qz1e.entry_call initial union_body s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
catalog_directory s hp directory segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\
catalog_directory t top directory more records zones /\
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\
separated_builder_index t bs pl rows n bo arr tx log builder buf more records zones /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros owns M At (h & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique0 & Group & Bounds)
Dir (bx & by_ & BR & TR & GR & SX) IX Bin Tin Sizes D S Dst Src Run.
pose proof(proj1 Dir)as H';unfold heap_ptr_at in H,H';rewrite H' in H;injection H as <-.
destruct(record_groups_agree s hp hp bs tx _ _ old fresh bx by_ owns owns Block Tx Group BR TR GR)as(<- & <-).
destruct(IX hp old fresh H' Block Tx Group)as(index & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog).
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|IndexPart] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))IndexPart)as Away.
unfold segment_apart in Away|-*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }

destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other(pre++(post++fresh)))by(apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
pose proof Unique0 as Unique;rewrite ListEq in WithIndex,Unique,SX.
destruct(group_union_preserves_directory initial s t hp extended pre item (post++fresh) other directory segments records zones ret
M At ltac:(congruence) ltac:(congruence) Peer ltac:(congruence) Unique ExtBounds Dir Al Limit WithIndex SX Run)
as(stop & arrays & Ptr & Align & Span & FinalDir & Growth & WideGroup & Sep & Keep).
set(more:=external_regions segments hp stop)in *.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a R W;exact(Keep b len a (or_introl(or_introl R))W). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
pose proof(direct_union_global_frame s t ret Code Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(cbn;tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(cbn;tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c K;apply(W bs 80 c);[left;left;auto|exact K]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c K;apply(W tx 72 c);[right;auto|exact K]]. }
pose proof(replaced_binding_list pre item (post++fresh) arrays)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(B':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old').
{ refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(T':List.Forall2(represents_block_row t tx)tx_rows fresh').
{ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
rewrite NewList in WideGroup,Sep.
assert(Group':instance_group t stop owns(old'++fresh')).
{ split;[|exact(proj2 WideGroup)].
intros r I;destruct(proj1 WideGroup r I)as(Ready & Away).
exact(conj Ready(fun b len p bytes O R=>Away b len p bytes (or_introl O)R)). }
assert(ND:List.NoDup(map table_address(old'++fresh'))).
{ rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists stop,old',fresh';split;[exact Ptr|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B'|split;[exact T'|split;[exact ND|split;[exact Group'|]]]].
intros b len R;specialize(Bounds b len R);lia. }
assert(IndexReady':instance_ready t stop index).
{ destruct IndexReady as(Lo & Width & Wide & Live);split;[exact Lo|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes index) _ Live (proj1 Span) Width eq_refl Dom Byte _).
intros b len a Seg Cell;exact(Keep b len a (or_introl(or_intror Seg))Cell). }
assert(IndexName':FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index))).
{ rewrite(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)Code (proj2 union_preserves_builder_index) _ _ Run).
exact IndexName. }
exists stop,more;split;[exact(proj1 Span)|split;[exact Growth|split;[exact FinalDir|split;[exact Active|split]]]].
- exists old',fresh';exact(conj B'(conj T'(conj Group' Sep))).
- split;[|exact W].
intros top xs ys Ht Bx Tx' Gx;unfold heap_ptr_at in Ht,Ptr;rewrite Ptr in Ht;injection Ht as <-.
destruct(record_groups_agree t stop stop bs tx _ _ old' fresh' xs ys owns owns B' T' Group' Bx Tx' Gx)as(<- & <-).
exists index;split;[exact IndexName'|split;[exact IndexWidth|split;[exact IndexOrder|split;[exact IndexReady'|split;[|split;[exact IndexBuf|]]]]]].
+ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
* exact(IndexApart b len p bytes (or_introl Prefix) Part).
* exact(IndexApart b len p bytes (or_intror(or_introl TxPart)) Part).
* pose proof(proj2(proj1 WideGroup r I)p bytes b len (or_intror Part)R)as A.
unfold segment_apart in *;tauto.
+ exact(catalog_relocated_table s t hp stop directory segments records zones index index Dir IndexCatalog IndexReady' eq_refl (or_introl eq_refl)).
Qed.
End Qz143f.

Module Qz1440.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Theorem mixed_indexed_block_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached Qz1e.entry_call initial union_body s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->
runtime_catalog_apart_from_packet t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M At (h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Dst Src Run.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(row_binding_member s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh))(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre (post++fresh)item r))as Incl.
destruct(mixed_union_preserves_directory initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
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
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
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
split;[rewrite(run_keeps_key _ _ (proj1 union_preserves_builder_index)(union_body,s)(path_code _ _ (proj1 M) _ _ At)(proj2 union_preserves_builder_index) _ _ Run);exact IndexName|].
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
** split;[intros b len Q;apply DirGap;exact(directory_read_piece_origin s t hp top directory parts more records zones Dir (fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qz1440.

Module Qz1441.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz1437 Qz1039 Qz1033 Qz1032.
Lemma matched_withdrawal_rows off:List.In off [24;8;40;16;48] ->
exists br tr,List.In br block_rows /\List.In tr tx_rows /\record_offset br=off /\record_offset tr=off /\record_key_size br=record_key_size tr.
Proof.
intros [<-|[<-|[<-|[<-|[<-|[]]]]]].
- exists(Build_record_table 24 52 56 128),(Build_record_table 24 52 56 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 8 20 24 128),(Build_record_table 8 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 40 52 56 32),(Build_record_table 40 52 56 8);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 16 20 24 128),(Build_record_table 16 20 24 32);cbn[block_rows tx_rows List.In];tauto.
- exists(Build_record_table 48 32 32 32),(Build_record_table 48 32 32 8);cbn[block_rows tx_rows List.In];tauto.
Qed.
Theorem active_withdrawal_one_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log builder cell storage off:
mapped initial ->reached Qz1e.entry_call initial (union_field_call off)s ->
List.In off [24;8;40;16;48] ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
88<=w2n cell ->w2n cell+8<=w2n bs ->leaf_table_slot s tx 32 storage ->gas_cell s storage 24=Word(n2w 0) ->
evaluate(union_field_call off,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\leaf_table_slot t tx 32 storage /\
gas_cell t storage 24=Word(n2w 0) /\memory t cell=memory s cell.
Proof.
intros M At In G Front Prior Storage Zero Run.
pose proof G as(hp & old & fresh & Ptr & A & Max & BFit & TFit & B & T & Block & Tx & ND & Rest).
destruct(matched_withdrawal_rows off In)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
B T DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
destruct(active_group_union initial en end_ bs pl rows n bo arr tx log builder br tr _ _ val M
(reached_child _ _ _ _ _ _ At Edge) Ge Brow Tr Width De Se Dst Src Body)as(New & Words & Counts).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Old:gas_cell en tx 32=Word storage)
by(change(gas_cell(state_frame en)tx 32=Word storage);rewrite Entry;exact(proj2 Storage)).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact New|].
split.
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Storage)|].
change(gas_cell(state_frame t)tx 32=Word storage);rewrite Exit;unfold gas_cell;change(memory end_ (tx+n2w 32)%w=Word storage).
rewrite(Words tx 72);[exact Old|right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split.
+ change(gas_cell(state_frame t)storage 24=Word(n2w 0));rewrite Exit;change(gas_cell end_ storage 24=Word(n2w 0)).
rewrite(Counts 32 storage ltac:(vm_compute;tauto) Old);change(gas_cell(state_frame en)storage 24=Word(n2w 0));rewrite Entry;exact Zero.
+ change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite Exit,<-Entry;apply(Words (n2w 88)(w2n bs+80-88));[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz1441.

Module Qz1442.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Theorem direct_growing_catalog_union {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet) in
mapped initial ->reached Qz1e.entry_call initial (union_field_call off)s ->List.In off [24;8;40;16;48] ->
Inv s ->evaluate(union_field_call off,s)=(None,t) ->Inv t /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(matched_withdrawal_rows off Off)as(br & tr & Br & Tr & Bo & To & Width).
assert(Brow:List.In br(block_rows++[account_index_table]))by(apply in_or_app;auto).
destruct(row_binding_member s bs _ _ br Block Brow)as(pre & target & post & _ & (DS & _)).
destruct(row_binding_member s tx _ _ tr Tx Tr)as(pre1 & source & post1 & _ & (SS & _)).
rewrite Bo in DS;rewrite To in SS.
destruct(direct_union_return s t off bs tx (table_address source)(table_address target)(path_code _ _ (proj1 M) _ _ At)
Bs Ts DS SS Run)as(en & end_ & val & Edge & Dst & Src & Entry & Body & Exit).
pose proof(growing_runtime_catalog_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:gas_cell en bs(record_offset br)=Word(table_address target))
by(change(gas_cell(state_frame en)bs(record_offset br)=Word(table_address target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:gas_cell en tx(record_offset tr)=Word(table_address source))
by(change(gas_cell(state_frame en)tx(record_offset tr)=Word(table_address source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
destruct(bound_block_union initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as(Gt & Keep).
pose proof(mixed_indexed_block_union initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body)as Ct.
split;[exact(growing_runtime_catalog_frame end_ t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Exit(conj Gt Ct))|].
assert(P:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(early_catalog_fields_from_region_frame en end_ bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qz1442.

Module Qz1443.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc7c Qz64f Qz64e Qz54 Qz378 Qz49 Qz5 Qz81 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition memory_only_control (p:prog 64):=match p with Assign Global _ _=>true|_=>fee_primitive p end.
Lemma memory_only_control_sound {F} root(start:state 64 F)frame p:
memory_only_control p=true ->normal_frame root start (fun s=>holds frame(memory s))p.
Proof.
destruct p;try solve[apply primitive_frame_control];try discriminate.
destruct v;[discriminate|];intros _ s t r R E Good Held;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]in E;[destruct(is_valid_value _ _ _ _)in E|];injection E as <- <-;exact Held.
Qed.
Fixpoint returning_memory_reader (depth:nat) f:bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with
|O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (p,_))=>checked_frame_control memory_only_control (returning_memory_reader d)p|None=>false end end.
Lemma returning_memory_reader_sound {F} root(start:state 64 F)frame depth:
code start=guest_table ->returning_frame_calls root start (fun s=>holds frame(memory s))(returning_memory_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_memory_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP guest_table f)as[[args [b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start _ C memory_only_control (returning_memory_reader d) IH
(memory_only_control_sound root start frame) b Safe s t _ R Run Logic.I).
Qed.
End Qz1443.

Module Qz1444.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qze1 Qz101e Qz3 Qz5 Qz81 Qz31e Qz1010 Qz1e.

Definition calls_from f (d:funname*(list(varname*shape)*(prog 64*shape))) :=
match allcalls f (fst(snd(snd d))) with []=>[]|_=>[fst d] end.
Definition guest_callers f:=flat_map(calls_from f)(functions guestAst).

Lemma calling_declaration fs g ps b rt f args:
FLOOKUP(FUPDATE_LIST FEMPTY fs)g=Some(ps,(b,rt)) ->In args(allcalls f b) ->In g(flat_map(calls_from f)fs).
Proof.
intros D Site;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V.
apply in_flat_map;exists(g,(ps,(b,rt)));split;[exact V|].
unfold calls_from;cbn[fst snd];destruct(allcalls f b);[contradiction|now left].
Qed.

Local Opaque guestAst.
Theorem unique_guest_caller {F} root(start caller:state 64 F) q f args g params body result:
code start=guest_table ->allcalls f root=[] ->guest_callers f=[g] ->
FLOOKUP guest_table g=Some(params,(body,result)) ->
reached root start q caller ->calls_here q f args ->
exists site before xs ls,reached root start site before /\calls_here site g xs /\
Qz81.entry_call before g xs body ls result /\lreach body(set_locals ls(dec_clock before))q caller.
Proof.
intros C Init Only Decl At Here.
destruct(activation_split _ _ _ _ At)as[Local|(p & s & name & xs & b & ls & rt & Path & Call & Enter & Local)].
{ pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as I;now rewrite Init in I. }
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path)in L.
destruct(FLOOKUP guest_table name)as[[ps [pc sh]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate].
assert(DF:FLOOKUP(FUPDATE_LIST FEMPTY (functions guestAst))name=Some(ps,(pc,sh))) by exact D.
pose proof(calling_declaration (functions guestAst) _ _ _ _ _ _ DF (allcalls_reach _ _ _ _ _ _ Local Here))as Member.
change(In name(guest_callers f))in Member;rewrite Only in Member;destruct Member as[Eq|[]];subst name;rewrite Decl in D;injection D as <- <- <-.
exists p,s,xs,ls;auto.
Qed.

Example reflected_fill_callers:
guest_callers(strlit "_node_rlp_fill")=[strlit "node_rlp"] /\
guest_callers(strlit "node_rlp")=[strlit "node_hash"] /\
guest_callers(strlit "node_hash")=[strlit "mpt_root"].
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Abbreviation rlp_name:=(strlit "node_rlp").
Local Abbreviation hash_name:=(strlit "node_hash").
Local Abbreviation root_name:=(strlit "mpt_root").
Local Abbreviation fill_name:=(strlit "_node_rlp_fill").
Example wrapper_decls:
FLOOKUP guest_table rlp_name=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP guest_table hash_name=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)) /\
FLOOKUP guest_table root_name=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem fill_call_root_chain {F}(start caller:state 64 F) q args:
code start=guest_table ->reached Qz1e.entry_call start q caller ->calls_here q fill_name args ->
exists root_entry hash_site hash_caller hash_args hash_locals
rlp_site rlp_caller rlp_args rlp_locals,
reached Qz1e.entry_call start(function_body guestFn_mpt_root)root_entry /\
lreach(function_body guestFn_mpt_root)root_entry hash_site hash_caller /\
calls_here hash_site hash_name hash_args /\
Qz81.entry_call hash_caller hash_name hash_args(function_body guestFn_node_hash)hash_locals One /\
lreach(function_body guestFn_node_hash)(set_locals hash_locals(dec_clock hash_caller))rlp_site rlp_caller /\
calls_here rlp_site rlp_name rlp_args /\
Qz81.entry_call rlp_caller rlp_name rlp_args(function_body guestFn_node_rlp)rlp_locals (Comb[One;One]) /\
lreach(function_body guestFn_node_rlp)(set_locals rlp_locals(dec_clock rlp_caller))q caller.
Proof.
intros C At Here;destruct reflected_fill_callers as(R & H & T);destruct wrapper_decls as(DR & DH & DT).
destruct(unique_guest_caller Qz1e.entry_call start caller q fill_name args _ _ _ _ C eq_refl R DR At Here)
as(r & v & ra & rl & AR & CR & ER & LR).
destruct(unique_guest_caller Qz1e.entry_call start v r rlp_name ra _ _ _ _ C eq_refl H DH AR CR)
as(h & u & ha & hl & AH & CH & EH & LH).
destruct(unique_guest_caller Qz1e.entry_call start u h hash_name ha _ _ _ _ C eq_refl T DT AH CH)
as(p & z & xs & ls & AP & CP & EP & LP).
exists(set_locals ls(dec_clock z)),h,u,ha,hl,r,v,ra,rl.
split;[|auto 8].
refine(reached_child _ _ _ _ _ _ AP _).
destruct p;cbn[calls_here]in CP;try contradiction;destruct CP as[-> ->];
first[eapply called_run;exact EP|eapply bound_run;exact EP].
Qed.
End Qz1444.

Module Qz1445.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz101e Qz3 Qz5 Qz81 Qz31e Qz1010 Qz1e Qz1019 Qz1011 Qz415 Qz94 Qz54 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma reach_after_early_return {F} g early tail (s u:state 64 F) q f args:
lreach(Seq(If g early panLang.Skip)tail)s q u ->calls_here q f args ->
ends_in_return early=true ->allcalls f (If g early panLang.Skip)=[] ->
eval s g=Some(ValWord(n2w 0)) /\lreach tail s q u.
Proof.
intros At Here Stops Empty;destruct(lreach_seq _ _ _ _ _ At)as[(-> & _)|[Inside|(v & Guard & Rest)]].
- contradiction.
- pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Guard.
+ apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in Guard;injection Guard as <-;auto.
+ exfalso;exact(return_never_normal early Stops s v Guard).
Qed.

Local Lemma binding_call_state {F} k sh name xs tail (s u:state 64 F) q args:
lreach(DecCall k sh name xs tail)s q u ->calls_here q name args ->allcalls name tail=[] ->u=s /\args=xs.
Proof.
intros At Here Empty;destruct(lreach_deccall _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b & ls & rt & val & z & _ & _ & _ & Inside)].
- destruct Here as[_ ->];auto.
- pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
Qed.

Theorem root_hash_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_mpt_root)en q caller ->calls_here q(strlit "node_hash")args ->
exists v,eval en(panLang.Load One(increment(strlit "m")(n2w 0)))=Some v /\
caller=set_var(strlit "root")v en /\args=[Var Local(strlit "root")] /\v<>ValWord(n2w 0).
Proof.
intros At Here;cbn[function_body guestFn_mpt_root body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToHash).
destruct(binding_call_state _ _ _ _ _ _ _ _ _ ToHash Here eq_refl)as(S & A).
exists v;split;[exact R|split;[exact S|split;[exact A|]]].
intro Eq;subst v;cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;discriminate G.
Qed.

Import Qz1025.
Theorem hash_rlp_checked_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_node_hash)en q caller ->calls_here q(strlit "node_rlp")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 24)))=Some(ValWord(n2w 0)) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en /\args=[Var Local(strlit "node")].
Proof.
intros At Here;cbn[function_body guestFn_node_hash body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToRlp).
pose proof(passed_nonzero_test _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(binding_call_state _ _ _ _ _ _ _ _ _ ToRlp Here eq_refl)as(S & A).
auto.
Qed.




Import Qz9a.
Local Lemma mpt_guard_false {F} g args(s t:state 64 F):
code s=guest_table ->evaluate(If g(Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;now subst.
- exfalso;exact(mpt_fail_cannot_finish s t args None C E Logic.I).
Qed.

Theorem rlp_fill_checked_prefix {F}(en caller:state 64 F) q args:
code en=guest_table ->lreach(function_body guestFn_node_rlp)en q caller ->calls_here q(strlit "_node_rlp_fill")args ->
eval en(panLang.Load One(increment(strlit "node")(n2w 8)))=Some(ValWord(n2w 0)) /\
(exists tag,eval(set_var(strlit "cached")(ValWord(n2w 0))en)(panLang.Load One(increment(strlit "node")(n2w 0)))=Some(ValWord tag) /\ tag<>n2w 0) /\
caller=set_var(strlit "cached")(ValWord(n2w 0)) en /\args=[Var Local(strlit "node")].
Proof.
intros C At Here;cbn[function_body guestFn_node_rlp body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> & _)|(v & R & Tail)];[contradiction|].
destruct(reach_after_early_return _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G & ToCheck).
pose proof(passed_nonzero_test _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(lreach_seq _ _ _ _ _ ToCheck)as[(-> & _)|[Inside|(w & Guard & Rest)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Inside Here)as I;exact(False_rect _ I). }
pose proof(passed_zero_test _ _ (mpt_guard_false _ _ (set_var(strlit "cached")(ValWord(n2w 0))en) w C Guard))as Tag.
pose proof(mpt_fail_guard _ _ (set_var(strlit "cached")(ValWord(n2w 0)) en) _ C Guard)as ->.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(w & _ & End)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Inside)as[(-> & ->)|(b & u & Edge & _)];[|inversion Edge].
destruct Here as[_ ->];auto.
- pose proof(allcalls_reach _ _ _ _ _ _ End Here)as I;exact(False_rect _ I).
Qed.
End Qz1445.

Module Qz1446.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1444 Qz1445 Qz81 Qz31e Qz31f Qz318 Qz1e Qz3 Qz5 Qze1 Qz1010 Qz1 Qz1011 Qz1c5 Qzfbb Qz313 Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition fill_marker(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _) =>
bool_decide(f=strlit "scratch_mark") && bool_decide(g=strlit "scratch_alloc")
| _=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:
forallb(declaration_origin fill_marker fill_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent fill_marker(fun _=>false))(fun _=>true)Qz1e.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma node_entry {F}(s:state 64 F) f body ls sh key node:
code s=guest_table ->
FLOOKUP guest_table f=Some([(strlit "node",One)],(body,sh)) ->
Qz81.entry_call s f [Var Local key] body ls sh ->has_word s key node ->
has_word(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(entry_locals _ _ _ _ _ _ _ _ _ [ValWord node] C Decl En
ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_ & ->);reflexivity.
Qed.

Theorem reached_fill_cache_misses {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1e.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0) /\
memaddrs en(node+n2w 24)%w /\memory en(node+n2w 24)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)
as(q & caller & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold fill_name in Name;apply bool_decide_spec in Name;subst f.
destruct(fill_call_root_chain start caller q args C Path Here)
as(root & hsite & hc & hargs & hls & rsite & rc & rargs & rls & Root & HPath & HSite & HEnter & RPath & RSite & REnter & FPath).
destruct(root_hash_prefix _ _ _ _ HPath HSite)as(rv & Read & -> & -> & Nonzero).
destruct(scalar_load_word _ _ _ Read)as(node & ->).
destruct(loaded_value_address _ _ _ Read)as(addr & E & Mem & Value).
destruct(add_inputs _ _ _ _ E)as(h & z & H & Z & A);cbn[eval]in Z;injection Z as <-.
injection A as ->;rewrite(proj1 WORD_ADD_0)in Mem,Value.
pose proof(path_code _ _ C _ _ Root)as Code.
assert(Key:has_word(set_var(strlit "root")(ValWord node)root)(strlit "root")node) by reflexivity.
lazymatch type of HEnter with Qz81.entry_call ?st _ _ _ _ _=>pose proof(node_entry st _ _ _ _ _ _ Code (proj1(proj2 wrapper_decls)) HEnter Key)as HashNode end.
destruct(hash_rlp_checked_prefix _ _ _ _ RPath RSite)as(Digest & -> & ->).
destruct(loaded_value_address _ _ _ Digest)as(address & A24 & D24 & V24).
lazymatch type of HashNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 24))=Some(ValWord address))in A24;
rewrite(increment_eval st _ _ (n2w 24) HashNode)in A24 end.
injection A24 as <-.
lazymatch type of FPath with lreach _ ?en0 _ _=>assert(RlpNode:has_word en0(strlit "node")node) end.
{ eapply node_entry;[exact Code|exact(proj1 wrapper_decls)|exact REnter|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact HashNode. }
lazymatch type of FPath with lreach _ ?st _ _=>destruct(rlp_fill_checked_prefix st _ _ _ Code FPath Here)as(Miss & (tag & Tag & NZ) & -> & ->) end.
destruct(loaded_value_address _ _ _ Miss)as(a & Ea & Da & Va).
destruct(loaded_value_address _ _ _ Tag)as(b & Eb & Db & Vb).
lazymatch type of RlpNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 8))=Some(ValWord a))in Ea;
rewrite(increment_eval st _ _ (n2w 8) RlpNode)in Ea;
assert(TNode:has_word(set_var(strlit "cached")(ValWord(n2w 0))st)(strlit "node")node)
by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode)
end.
lazymatch type of TNode with has_word ?st _ _=>
change(eval st(increment(strlit "node")(n2w 0))=Some(ValWord b))in Eb;
rewrite(increment_eval st _ _ (n2w 0) TNode),(proj1 WORD_ADD_0)in Eb end.
injection Ea as <-;injection Eb as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);unfold lookup_code in Look.
lazymatch type of Look with context[code ?st]=>change(code st)with(code root)in Look end.
rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as _ Eq|discriminate].
subst sh.
exists root,h,node;refine(conj Root(conj H(conj Mem(conj Value(conj _ (conj _ (conj eq_refl (conj Db(conj _ (conj Da (conj Va (conj D24 V24)))))))))))).
- intros ->;apply Nonzero;reflexivity.
- eapply node_entry;[exact Code|exact Fn|exact Enter|].
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode.
- intros Z;apply NZ.
assert(Eq:panSem.Word tag=panSem.Word(n2w 0))by exact(eq_trans(eq_sym Vb)Z).
now injection Eq.
Qed.

Theorem reached_fill_eligible_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1e.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root /\
memaddrs en node /\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w /\memory en(node+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct(reached_fill_cache_misses start en C At)
as(root & h & n & R & H & D & Read & NZ & N & Frame & T & Non & DC & Miss & _).
exists root,h,n;exact(conj R(conj H(conj D(conj Read(conj NZ(conj N(conj Frame(conj T(conj Non(conj DC Miss)))))))))).
Qed.

Theorem reached_fill_root_origin {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1e.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\
node<>n2w 0 /\has_word en(strlit "node")node /\state_frame en=state_frame root.
Proof.
intros C At;destruct(reached_fill_eligible_origin start en C At)as(root & h & node & Visit & Handle & D & Read & NZ & Nd & Frame & _).
exists root,h,node;exact(conj Visit(conj Handle(conj D(conj Read(conj NZ(conj Nd Frame)))))).
Qed.

Import Qzb53 Qzb51.
Corollary fill_origin_layout {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists root h node,reached Qz1e.entry_call start(function_body guestFn_mpt_root)root /\
has_word root(strlit "m")h /\memaddrs root h /\memory root h=panSem.Word node /\node<>n2w 0 /\
has_word en(strlit "node")node /\state_frame en=state_frame root /\
(typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(reached_fill_root_origin start en C At)
as(root & h & node & Visit & Handle & Domain & Cell & Live & Local & Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp & rootnode & nodes & kinds & Pool & Data & Read & Child).
rewrite Cell in Read;injection Read as <-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root (state_frame en) h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.

Example reflected_root_owners:
guest_callers(strlit "mpt_root")=[strlit "build_mpt_indexed";strlit "compute_state_root"].
Proof. vm_compute;reflexivity. Qed.

Theorem reached_fill_rlp_frame {F}(start en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn__node_rlp_fill)en ->
exists rlp,reached Qz1e.entry_call start(function_body guestFn_node_rlp)rlp /\state_frame en=state_frame rlp.
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(unique_guest_caller Qz1e.entry_call start u q (strlit "_node_rlp_fill") args _ _ _ _ C eq_refl
(proj1 reflected_fill_callers)(proj1 wrapper_decls) Path Here)as(p & s & xs & bindings & Earlier & Call & Act & Local).
set(rlp:=set_locals bindings(dec_clock s))in *.
assert(Visit:reached Qz1e.entry_call start(function_body guestFn_node_rlp)rlp).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
destruct(rlp_fill_checked_prefix rlp _ _ _ (path_code _ _ C _ _ Visit) Local Here)as(_ & _ & -> & _).
exists rlp;exact(conj Visit eq_refl).
Qed.
End Qz1446.

Module Qz1447.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1444 Qz1446 Qz31f Qze1 Qz31e Qz1e Qz1010 Qz81 Qz318 Qz5 Qz3 Qz101e.
Open Scope N_scope.
Local Definition root_shape(p:prog 64):bool:=
match p with Dec k One _ (Seq (If _ _ panLang.Skip) (DecCall _ One f _ _))=>
bool_decide(k=strlit "root") && bool_decide(f=strlit "node_hash")
|_=>false end.
Local Definition root_name(f:funname):bool:=bool_decide(f=strlit "mpt_root").
Local Example origin_checks:
forallb(declaration_origin root_shape root_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent root_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent root_shape(fun _=>false))(fun _=>true)Qz1e.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition arg k:=Var Local(strlit k):exp 64.
Local Example root_args:
allcalls(strlit "mpt_root")(function_body guestFn_build_mpt_indexed)=[[arg "m";arg "out"]] /\
allcalls(strlit "mpt_root")(function_body guestFn_compute_state_root)=[[arg "mpt";arg "root"];[arg "state_mpt";arg "out"]].
Proof. vm_compute;auto. Qed.
Local Example declarations:
FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)) /\
FLOOKUP guest_table(strlit "compute_state_root")=Some([(strlit "out",One)],(function_body guestFn_compute_state_root,One)).
Proof. vm_compute;auto. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_root_owner {F}(start root:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_mpt_root)root ->
exists body en site caller args ls,
reached Qz1e.entry_call start body en /\lreach body en site caller /\calls_here site(strlit "mpt_root")args /\
Qz81.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls One /\root=set_locals ls(dec_clock caller) /\
((body=function_body guestFn_build_mpt_indexed /\args=[arg "m";arg "out"]) \/
(body=function_body guestFn_compute_state_root /\(args=[arg "mpt";arg "root"] \/args=[arg "state_mpt";arg "out"]))).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming root_shape(fun _=>false)root_name D P _ start root _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path),(proj2(proj2 wrapper_decls))in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1e.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "mpt_root") args DF A)as M.
change(In name(guest_callers(strlit "mpt_root")))in M;rewrite reflected_root_owners in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct root_args as(BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_build_mpt_indexed)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(function_body guestFn_build_mpt_indexed)))in A;rewrite BA in A;destruct A as[<-|[]];auto.
- rewrite S in Decl;assert(T:pc=function_body guestFn_compute_state_root)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(function_body guestFn_compute_state_root)))in A;rewrite SA in A;destruct A as[<-|[<-|[]]];auto.
Qed.
End Qz1447.

Module Qz1448.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1444 Qze1 Qz31e Qz1010 Qz81 Qz5 Qz3 Qz101e Qz1019 Qz1011 Qz968 Qz956 Qz955.
Local Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Lemma inside_binding {F} k sh name xs tail(s u:state 64 F) q args:
lreach(DecCall k sh name xs tail)s q u ->calls_here q(strlit "mpt_root")args ->name<>strlit "mpt_root" ->
exists v,lchild(DecCall k sh name xs tail)s tail v /\lreach tail v q u.
Proof.
intros R Here Diff;destruct(lreach_first _ _ _ _ R)as[(-> & _)|(t & v & E & Rest)].
- destruct Here as[X _];congruence.
- inversion E;subst;eexists;split;[exact E|exact Rest].
Qed.
Theorem indexed_root_call_prefix {F}(en caller:state 64 F) q args:
lreach(function_body guestFn_build_mpt_indexed)en q caller ->calls_here q(strlit "mpt_root")args ->
exists marked init,
lchild(function_body guestFn_build_mpt_indexed)en index_new_call marked /\
lchild index_new_call marked initialized_index init /\
let head:=set_var(strlit "i")(ValWord(n2w 0))init in
reached(function_body guestFn_build_mpt_indexed)en index_loop head /\
evaluate(index_loop,head)=(None,caller) /\
reached(function_body guestFn_build_mpt_indexed)en index_root_tail caller.
Proof.
intros R Here;destruct(inside_binding _ _ _ _ _ _ _ _ _ R Here ltac:(discriminate))as(m & Mark & R1).
destruct(inside_binding _ _ _ _ _ _ _ _ _ R1 Here ltac:(discriminate))as(init & New & R2).
destruct(lreach_dec _ _ _ _ _ _ _ R2)as[(-> & _)|(v & Read & R3)];[contradiction|].
injection Read as <-.
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[InLoop|(post & Run & R4)]];[contradiction| |].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ InLoop Here)). }
destruct(lreach_seq _ _ _ _ _ R4)as[(-> & _)|[InCall|(end_ & _ & Suffix)]];[contradiction| |].
2:{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Suffix Here)). }
destruct(lreach_first _ _ _ _ InCall)as[(_ & ->)|(p & s & E & _)];[|inversion E].
exists m,init;split;[exact Mark|split;[exact New|]].
set(head:=set_var(strlit "i")(ValWord(n2w 0))init).
assert(I:reached(function_body guestFn_build_mpt_indexed)en initialized_index init)
by exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)).
assert(P:reached(function_body guestFn_build_mpt_indexed)en(Seq index_loop index_root_tail)head).
{ eapply reached_child;[exact I|apply dec_run;reflexivity]. }
split;[exact(reached_child _ _ _ _ _ _ P (seq_left_run _ _ _))|].
split;[exact Run|exact(reached_child _ _ _ _ _ _ P (seq_right_run _ _ _ _ Run))].
Qed.
End Qz1448.

Module Qz1449.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1448 Qzae1 Qzb9b Qzb5c Qzb1e Qz159 Qzb54 Qzb53 Qz9f7 Qz9b1 Qz8f3 Qz956 Qz955 Qz197 Qz932 Qz389 Qz173 Qz1e Qz81 Qz1011 Qze1 Qze3 Qz31e Qz1010 Qz1 Qz3 Qz5 Qz23 Qz8ad Qz450 Qz5d5 Qz44f Qz18 Qz42 Qz968 Qz282 Qz4f Qz951 Qzb9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):
lchild(DecCall k sh name xs tail)s tail t ->
exists b ls rt val z,Qz81.entry_call s name xs b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.

Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
lreach(function_body guestFn_build_mpt_indexed)entry site caller ->calls_here site(strlit "mpt_root")args ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
indexed_descriptor_call entry mark arr n ->(0<n ->descriptor_order start hdr arr) ->
w2n hdr<=w2n mark ->w2n mark<=w2n heap_limit ->sponge_block_table entry hdr ->lower<=clock caller ->
has_word caller(strlit "m")mark /\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(indexed_root_call_prefix entry caller site args Lex Here)as(en & init & Mark & New & Head & Loop & Tail).
assert(Init:reached Qz1e.entry_call start initialized_index init).
{ exact(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (lchild_child _ _ _ _ Mark)) (lchild_child _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc & ls & rt & val & z & (vs & A & Look & Tick) & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock entry)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b & ps & sh & v & fin & Enter & Build & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with Qz81.entry_call ?st ?name ?xs ?body ?ls ?rt=>
destruct(entry_locals st name xs body ls rt _ _ _ [ValWord(n2w 0);ValWord(n2w 0)] C Fn Enter eq_refl)as(-> & ->) end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ v C Hp Fit R S Build)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in * end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
destruct(reached_indexed_empty_layout start u M (declaration_base _ _ _ D) Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(initialized_index_loop_closed input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph & _ & Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order
mark head caller Hp Low Owned Inv Head);try assumption.
- intros key [<-|[<-|[]]];unfold head,u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End Qz1449.

Module Qz144a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1446 Qz1447 Qz1449 Qzb53 Qzb51 Qzb5c Qzb1e Qz159 Qz4f Qz8f3 Qz1e Qz1010 Qz81 Qz31e Qze1 Qz3 Qz5 Qz1 Qz450 Qz23 Qz5d5 Qz54 Qz1444 Qz1011.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma root_handle_argument {F}(s:state 64 F) key dst ls h:
code s=guest_table ->
Qz81.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](function_body guestFn_mpt_root)ls One ->
has_word(set_locals ls(dec_clock s))(strlit "m")h ->has_word s key h.
Proof.
intros C Enter H;pose proof Enter as(vs & A & _).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as <-.
destruct(entry_locals s _ _ _ _ _ _ _ _ [v;out] C (proj2(proj2 wrapper_decls)) Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_ & ->).
unfold has_word in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.

Definition builder_encoding_inputs {F}(start entry:state 64 F):=exists hdr mark arr n,
indexed_descriptor_call entry mark arr n /\(0<n ->descriptor_order start hdr arr) /\
w2n hdr<=w2n mark /\ w2n mark<=w2n heap_limit /\ sponge_block_table entry hdr.
End Qz144a.

Module Qz144b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1444 Qz1446 Qz31f Qze1 Qz31e Qz1e Qz1010 Qz81 Qz318 Qz5 Qz3 Qz101e.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=
match p with DecCall _ One f [] (DecCall _ One g _ _)=>
bool_decide(f=strlit "heap_mark") && bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:
forallb(declaration_origin builder_shape builder_named)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent builder_shape(fun _=>false))(fun _=>true)Qz1e.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz1011 Qz144a Qzb5c Qzb5b Qz159 Qz8f3 Qzb1e Qz4f Qz1.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition header_builder_args: list(list(exp 64)):=
[[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition execute_builder_args: list(list(exp 64)):=
[[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:
guest_callers(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\
allcalls(strlit "build_mpt_indexed")(function_body guestFn_payload_header)=header_builder_args /\
allcalls(strlit "build_mpt_indexed")(function_body guestFn_execute_block)=execute_builder_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:
FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(function_body guestFn_payload_header,One)) /\
FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(function_body guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:
FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_builder_owner {F}(start entry:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)entry ->
exists body en site caller args ls,
reached Qz1e.entry_call start body en /\lreach body en site caller /\calls_here site(strlit "build_mpt_indexed")args /\
Qz81.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One /\entry=set_locals ls(dec_clock caller) /\
((body=function_body guestFn_payload_header /\In args header_builder_args) \/
(body=function_body guestFn_execute_block /\In args execute_builder_args)).
Proof.
intros C At;destruct origin_checks as(D & P & X).
destruct(reached_incoming builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs & _ & L & _);unfold lookup_code in L;rewrite(path_code _ _ C _ _ Path),builder_decl in L.
destruct(_ && _)%bool in L;[injection L as _ <-|discriminate].
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1e.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 lists_checked) in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B & S);destruct lists_checked as(_ & BA & SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite <-BA;exact A].
- rewrite S in Decl;assert(T:pc=function_body guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite <-SA;exact A].
Qed.

Definition builder_argument_bounds {F}(start caller:state 64 F) args:=exists hdr mark arr n out,
extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\
heap_ptr_at caller mark /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values caller arr mark n /\
(0<n ->descriptor_order start hdr arr) /\w2n hdr<=w2n mark /\w2n mark<=w2n heap_limit /\sponge_block_table caller hdr.
Theorem builder_input_from_arguments {F}(start caller:state 64 F)args ls:
code caller=guest_table ->
Qz81.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
builder_argument_bounds start caller args ->builder_encoding_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr & mark & arr & n & out & Args & Hp & Bound & Room & Values & Order & Low & Cap & Tab).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_ & ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End Qz144b.

Module Qz144c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1010 Qz1011 Qz1446 Qz81 Qz31e Qze1 Qz5 Qz3 Qzc5b Qz144b Qz101e Qze3.

Fixpoint prefix_before_calls (depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=
match depth with
|O=>Some p
|S n=>match p with
|Dec _ _ _ q=>prefix_before_calls n name q
|DecCall _ _ f _ q=>if bool_decide(f=name) then None else prefix_before_calls n name q
|Seq a b=>match allcalls name a with []=>prefix_before_calls n name b|_=>None end
|_=>None end end.

Lemma prefix_before_calls_sound {F} depth name p q (s u:state 64 F) target args:
prefix_before_calls depth name p=Some q ->lreach p s target u ->calls_here target name args ->
exists mid,reached p s q mid /\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+ destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)];[contradiction|].
pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+ lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
* pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
* destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+ destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
* destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
* pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid & At & Final);exists mid;split;[|exact Final].
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.

Example receipt_binding_before_builders:
prefix_before_calls 6 (strlit "build_mpt_indexed")(function_body guestFn_execute_block)=Some receipt_alloc.
Proof. reflexivity. Qed.
End Qz144c.

Module Qz144d.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc5b Qzcb8 Qz1c2 Qze6 Qz144c Qz31e Qz1011 Qze7 Qz7 Qz8c Qz5 Qz1010 Qz81 Qz1 Qz144b.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)block_body with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition receipt_root_allocation:=binding "rroot".
Definition bloom_allocation:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition allocated_call key size next:=DecCall(strlit key) One(strlit "alloc")[Const(n2w size)] next :prog 64.
Definition build_indexed args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:
tx_root_allocation=allocated_call "txroot" 32 (Seq(build_indexed [loc "txs";loc "ntx";loc "txroot"]) receipt_root_allocation) /\
receipt_root_allocation=allocated_call "rroot" 32 (Seq(build_indexed [loc "rcs";loc "ntx";loc "rroot"]) bloom_allocation) /\
bloom_allocation=allocated_call "bloom" 256 (Seq(discard "logs_bloom"[panLang.Load One (Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth (p:prog 64):nat:=
match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot") then O else S(tx_allocation_depth q)
|Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.




Import finite_map.
Import extra.
Import Qz4f Qz378 Qz159 Qze1 Qz3 Qz67 Qz101e.
Lemma execution_output_binding {F}(s caller:state 64 F) key size tail site args hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
lreach(allocated_call key size tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,lreach(allocated_call key size tail)s tail u /\lreach tail u site caller /\
has_word u(strlit key)hp /\memory u=memory s /\heap_ptr_at u(heap_next hp(n2w size)) /\
w2n hp+w2n(n2w size:word 64)<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros C Hp Cap Path Here.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs & Ar & L & _);rewrite A in Ar;injection Ar as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & P & Space & Limit & -> & Mem & G)end.
change(heap_ptr_at s ptr)in P;unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold heap_ptr_at;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma final_call_before_withdrawals {F}(s caller:state 64 F) call tail site args:
~In args(allcalls(strlit "build_mpt_indexed")call) ->
lreach(Seq call tail)s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u /\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & Rest)]].
- contradiction.
- exact(False_rect _ (Ex(allcalls_reach _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma lexical_route_append {F} p(s:state 64 F) q u r v:
lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End Qz144d.

Module Qz144e.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz144d Qzc5b Qzcb8 Qz144c Qze0 Qzfc Qz2e9 Qz55 Qz1010 Qz1011 Qz101e Qz31e Qz81.
Open Scope N_scope.
Fixpoint first_mark_before_call (mark:prog 64->bool) name p:option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q=>first_mark_before_call mark name q
|DecCall _ _ f _ q=>if bool_decide(f=name)then None else first_mark_before_call mark name q
|Seq a b=>match allcalls name a with []=>first_mark_before_call mark name b|_=>None end
|_=>None end.
Lemma first_mark_run {F} mark name p q(s u:state 64 F)target args:
first_mark_before_call mark name p=Some q ->lreach p s target u ->calls_here target name args ->
exists mid,caller_path mark q mid p s /\lreach q mid target u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[first_mark_before_call]in Check;
lazymatch type of Check with context[if mark ?p then _ else _]=>destruct(mark p)eqn:On in Check end;
try solve[injection Check as <-;exists entry;split;[apply at_mark;exact On|exact Path]];try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Rest)];[contradiction|].
inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(allcalls name p1)eqn:No in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[contradiction| |].
+ pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
+ destruct(IHp2 _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(bool_decide _)eqn:N in Check;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & st & Edge & Rest)].
+ destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
+ inversion Edge;subst;destruct(IHp _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
Lemma caller_path_lexical {F} mark q(t:state 64 F)p s:caller_path mark q t p s ->lreach p s q t.
Proof.
induction 1;[apply lr0| | |];eapply lexical_route_append;[eapply lrs;[apply lr0|eapply l_dec;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|apply l_seqr;eassumption]|exact IHcaller_path|
eapply lrs;[apply lr0|eapply l_cont;eassumption]|exact IHcaller_path].
Qed.
End Qz144e.

Module Qz144f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1443 Qz64f Qz64e Qze0 Qz81 Qz5 Qze1 Qz54 Qz378 Qz31e Qz144e Qzc5b Qzcb8 Qz144d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint prefix_frame_check (mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>prefix_frame_check mark allow q
|Seq a b=>checked_frame_control memory_only_control allow a &&prefix_frame_check mark allow b
|DecCall _ _ f _ q=>allow f &&prefix_frame_check mark allow q
|_=>false end.


Definition beacon_writing_helpers:=List.map strlit
["process_unchecked_system_transaction";"state_fresh_tx";"track_ancestor_access";
"decode_transaction";"process_transaction";"process_withdrawals";"process_general_purpose_requests";
"build_block_access_list_rlp";"compute_state_root"].
Definition beacon_writer f:=existsb(fun k=>bool_decide(f=k))beacon_writing_helpers.
End Qz144f.

Module Qz1450.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz144d Qzc5b Qzcb8 Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz81 Qz159 Qz4f Qz5 Qz3ab.
Open Scope N_scope.
Local Example txroot_outside_heap_writers:
forallb(excluded_entry(bind_key(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example beacon_tracks_floor:output_tail_floor_check beacon_call_site=true.
Proof. vm_compute;reflexivity. Qed.
Theorem txroot_preserves_beacon_floor {F}(s t:state 64 F)low:
code s=guest_table ->allocated_through low(globals s) ->reached beacon_call_site s tx_root_allocation t ->
exists hp,heap_ptr_at t hp /\low<=w2n hp<=w2n heap_limit.
Proof.
intros C Floor Path;exact(observed_output_floor (bind_key(strlit "txroot")) beacon_call_site s t tx_root_allocation low
txroot_outside_heap_writers C beacon_tracks_floor Floor Path eq_refl).
Qed.
End Qz1450.

Module Qz1451.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition fresh_tx_body_mark(p:prog 64):=match p with
|Seq(panLang.Call(Some(Some(Global,k),None)) f [Const _])_=>bool_decide(k=strlit "ts" /\f=strlit "alloc")
|_=>false end.
Local Example fresh_tx_exclusions:
forallb(excluded_entry fresh_tx_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry fresh_tx_body_mark init_only)(functions guestAst)=true /\
forallb(excluded_entry fresh_tx_body_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem beacon_fresh_transaction_frame input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start beacon_call_site b ->
allocated_through low(globals b) ->reached beacon_call_site b(function_body guestFn_state_fresh_tx)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct fresh_tx_exclusions as(A & I & W).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena fresh_tx_body_mark start s (function_body guestFn_state_fresh_tx) 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(observed_output_floor fresh_tx_body_mark beacon_call_site b s (function_body guestFn_state_fresh_tx) low W C
Qz1450.beacon_tracks_floor Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(heap_ptr_at s hp)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame (memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(fresh_transaction_preserves s t ret a (path_mapped _ _ _ _ M R) Run mark fp sp Ptr O ltac:(lia))as(next & _ & _ & _ & Same);exact Same.
Qed.
End Qz1451.

Module Qz1452.
Import finite_map.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz144f Qz1450 Qzcb8 Qz1e Qz5 Qz3 Qz81 Qze1 Qz31e Qz1010 Qz2ac Qz18 Qz8ad Qz6f8 Qz5d5 Qz5f7 Qz385 Qz3ab Qz378 Qz159 Qz3ad Qz3ac Qz5bf Qz318 Qz64f Qz54 Qz44f Qz8c7 Qz173 Qz450 Qz23 Qz330 Qz459 Qz454 Qz63 Qz4f Qz600.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1451 Qze0 Qzc5b Qz144d.
Definition other_beacon_writer f:=beacon_writer f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qz1452.

Module Qz1453.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1443 Qz64f Qz64e Qze0 Qz81 Qz5 Qze1 Qz54 Qz378 Qz31e Qz144e Qzc5b Qzcb8 Qz144d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint contextual_prefix_check (special mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):=
if mark p then true else match p with
|Dec _ _ _ q=>contextual_prefix_check special mark allow q
|Seq a b=>checked_frame_control special allow a &&contextual_prefix_check special mark allow b
|DecCall _ _ f _ q=>allow f &&contextual_prefix_check special mark allow q
|_=>false end.
Theorem contextual_prefix_sound {F} root(start:state 64 F)frame special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->normal_frame root start (fun st=>holds frame(memory st))p) ->returning_frame_calls root start (fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
reached root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply reached_child;[exact At|apply dec_run;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply reached_child;[exact At|apply seq_right_run;assumption]|].
exact(checked_normal_frame_control root start _ C special allow Calls Special
a Head s mid None (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply reached_child;[exact At|eapply continuation_run;eassumption].
+ pose proof H0 as(vs & Args & Look & Tick);rewrite(path_code _ _ C _ _ At)in Look.
assert(Body:reached root start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply bound_run;exact H0]).
exact(Calls f vs pc ls rt Allowed Look _ mid v Body H1 Held).
Qed.
Import Qz144f Qz1452 Qzd1b.
Definition literal_ancestor(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)
|_=>false end.
Lemma literal_ancestor_exact p:literal_ancestor p=true ->p=history_ancestor_call.
Proof.
destruct p;try discriminate;destruct o as[[[x|][y|]]|];try discriminate.
destruct l as[|e[|t l]];try discriminate;destruct e;try discriminate.
cbn[literal_ancestor];intros P;apply bool_decide_spec in P as[-> ->];reflexivity.
Qed.
Definition contextual_memory p:=literal_ancestor p ||memory_only_control p.
Definition seven_beacon_writers f:=other_beacon_writer f && negb(bool_decide(f=strlit "track_ancestor_access")).
Definition contextual_allows f:=seven_beacon_writers f || bool_decide(f=strlit "state_fresh_tx") ||returning_memory_reader 8 f.
Example contextual_prefix_checked:contextual_prefix_check contextual_memory (bind_key(strlit "txroot")) contextual_allows beacon_call_site=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1453.

Module Qz1454.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Import Qz64e.
Import Qz64f Qz31e Qz1010.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F -> Prop).
Definition lexical_frame p := forall s t r,lreach root start p s ->
evaluate(p,s)=(r,t) ->normal_control r ->P(state_frame s) ->P(state_frame t).
Definition lexical_frame_calls (allow:mlstring->bool) := forall site caller f args body ls rt,
lreach root start site caller ->calls_here site f args ->allow f=true ->entry_call caller f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->
P(state_frame caller) ->P(state_frame z).
Hypothesis Code:code start=guest_table.
Lemma lexical_frame_loop g b:lexical_frame b -> lexical_frame (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E Good Initial;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
destruct (negb _) eqn:Z;[|injection E as <- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;exact Initial|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (lrs _ _ _ _ _ _ R (l_wbody _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;first [exact(D I Initial)|exact(D Good Initial)]].
all:refine (IH (clock u) ltac:(lia) u eq_refl t r _ E Good (D I Initial));eapply lrs;[exact R|eapply l_wnext;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_lexical_frame_control special allow:lexical_frame_calls allow ->
(forall p,special p=true -> lexical_frame p) ->
forall p,checked_frame_control special allow p=true -> lexical_frame p.
Proof.
intros Env Special p;induction p;cbn [checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply lexical_frame_loop,IHp,Q].
all:intros st t r R E Good Initial;pose proof (lreach_code _ _ _ _ Code R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact Initial.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;exact Initial];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact Initial].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (lrs _ _ _ _ _ _ R (l_dec _ _ _ _ _ _ V S)) B Good Initial).
- destruct v;try discriminate Q;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact Initial.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (lrs _ _ _ _ _ _ R (l_seql _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact(D Good Initial)|];apply (IHp2 B _ _ _ (lrs _ _ _ _ _ _ R (l_seqr _ _ _ _ L)) E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
pose proof (lrs _ _ _ _ _ _ R (l_branch _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E Good Initial)|exact (IHp2 B _ _ _ BR E Good Initial)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;exact Initial].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof (Env _ _ _ _ _ _ _ R (conj eq_refl eq_refl) Q Entry _ v B) as D.
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact (D Initial).
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;exact Initial].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof (Env _ _ _ _ _ _ _ R (conj eq_refl eq_refl) A Entry _ v Run) as D.
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact (D Initial)];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (IHp B _ _ _ (lrs _ _ _ _ _ _ R (l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body Good (D Initial)).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;exact Initial];destruct (_ && _)%bool;injection E as <- <-;exact Initial.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;exact Initial.
Qed.
End NormalEffects.

Import Qz105f.
Lemma frame_at_lexical_site {F} root(start:state 64 F) P p:normal_frame root start P p ->lexical_frame root start P p.
Proof. intros All s t r Site;exact(All s t r(lreach_reached _ _ _ _ Site)). Qed.
Lemma call_at_lexical_site {F} root(start:state 64 F)P allow site u f args body ls rt:
code start=guest_table ->returning_frame_calls root start P allow ->
lreach root start site u ->calls_here site f args ->allow f=true ->entry_call u f args body ls rt ->
forall z v,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P(state_frame u) ->P(state_frame z).
Proof.
intros C All Visit Here A Entry;pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(enter_observed_call root start site u f args body ls rt At Here Entry)as Body.
destruct Entry as(vs & _ & L & _);rewrite(lreach_code _ _ _ _ C Visit)in L.
intros z v E;exact(All _ _ _ _ _ A L _ _ _ Body E).
Qed.
Import Qz1453 Qze0 Qz378.
Theorem lexical_prefix_frame {F} root(start:state 64 F)frame special mark allow q u p s:
code start=guest_table ->(forall p,special p=true ->lexical_frame root start (fun st=>holds frame(memory st))p) ->lexical_frame_calls root start (fun st=>holds frame(memory st))allow ->
caller_path mark q u p s ->contextual_prefix_check special mark allow p=true ->
lreach root start p s ->holds frame(memory s) ->holds frame(memory u).
Proof.
intros C Special Calls Trail;induction Trail;intros Check At Held;[exact Held| | |];cbn[contextual_prefix_check]in Check;rewrite H in Check.
- apply(IHTrail Check);[eapply lrs;[exact At|apply l_dec;assumption]|exact Held].
- apply Bool.andb_true_iff in Check as(Head & Rest);apply(IHTrail Rest);[eapply lrs;[exact At|apply l_seqr;assumption]|].
exact(checked_lexical_frame_control root start _ C special allow Calls Special
a Head s mid None (lrs _ _ _ _ _ _ At (l_seql _ _ _)) H0 Logic.I Held).
- apply Bool.andb_true_iff in Check as[Allowed Rest];apply(IHTrail Rest).
+ eapply lrs;[exact At|eapply l_cont;eassumption].
+ exact(Calls _ _ _ _ _ _ _ At (conj eq_refl eq_refl) Allowed H0 mid v H1 Held).
Qed.
End Qz1454.

Module Qz1455.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz628 Qz6fe Qz10d0 Qz1032 Qz1454 Qz64f Qz682 Qz14b Qz54 Qz629 Qz81 Qze1 Qz5 Qz3 Qz1 Qz18 Qz1e Qze3 Qz318 Qz1010 Qz44a Qz64e Qzde.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation builder:=(function_body guestFn_update_builder_from_tx).
Definition scan_readers:=map strlit ["htab_item";"htab_get";"memeq";"u256_eq"].
Definition merge_storage_updates:=map strlit ["htab_new";"htab_set";"htab_union_into"].
Definition scan_effects updates f:=listed_builder_call scan_readers f ||listed_builder_call updates f.


Lemma scan_calls_from_writers {F} root(s:state 64 F)P updates:
code s=guest_table ->lexical_frame_calls root s P (listed_builder_call updates) ->
lexical_frame_calls root s P (scan_effects updates).
Proof.
intros C U site x f args cmd ls rt Here Call Allowed Entry z v Run Prev.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(U site x f args cmd ls rt Here Call Writer Entry z v Run Prev)].
refine(call_at_lexical_site root s P (listed_builder_call scan_readers)site x f args cmd ls rt C _ Here Call Reader Entry z v Run Prev).
intros fn vs body loc shape Read Lookup en fin rv At Ev Live.
unfold listed_builder_call in Read;apply existsb_exists in Read as(name & In & Eq);apply bool_decide_spec in Eq;subst fn.
assert(Fm:state_frame fin=state_frame en);[|rewrite Fm;exact Live].
destruct In as[<-|[<-|[<-|[<-|[]]]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item);exact(pure_frame (function_body guestFn_htab_item) eq_refl en fin _ (path_code _ _ C _ _ At) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_htab_get);exact(get_return_frame en fin _ (path_code _ _ C _ _ At) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_memeq);exact(comparison_preserves_frame en fin _ (path_code _ _ C _ _ At) Ev).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq);exact(pure_frame (function_body guestFn_u256_eq) eq_refl en fin _ (path_code _ _ C _ _ At) Ev).
Qed.
End Qz1455.

Module Qz1456.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qze99 Qz6a1 Qz6a4 Qz1434 Qz1395 Qz17c Qz6a3 Qze96 Qz54.
Lemma inner_constructor_global_keys :
forallb (fun key=>forallb(entry_ok key field_constructors)(functions guestAst) &&
keeps_key key field_constructors (function_body guestFn_htab_new))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_inner_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:
let bytes:=w2n stop-w2n packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->
has_word s(strlit "key_len")(n2w 32) ->has_word s(strlit "cap")(n2w 8) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M Gap [Groups Catalog] K C Run.
pose proof Groups as(hp & old & fresh & warm & H & A & Hi & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
destruct(runtime_builder_write_counts s bs tx msg fence first owns Groups)as(h & r & d & ac & sc & H' & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in H,H';rewrite H in H';injection H' as <-.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
destruct(returned_record_constructor s t hp 32 32 4 rv M H ltac:(lia) Hi A ltac:(vm_compute;reflexivity) K C Run)
as(_ & top & End & Al & Size & New).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(run_keeps_key key _ Closed (_,s)(proj1 M) Checked _ _ Run). }
assert(Own:owns packet bytes)by(right;auto).
split.
- split.
+ refine(reserved_tables_across_packet s t bs tx msg fence first hp top owns packet bytes Groups H End Al ltac:(lia) Gap Own _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
+ refine(separated_packet_frame_keeps_apart s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M Catalog H End ltac:(lia) Groups Own Gap _ _ Dom Byte _);try(apply Names;cbn[List.In];tauto);intros;apply Keep;assumption.
- assert(P:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Field;apply(early_catalog_fields_from_region_frame s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R W;apply Keep;pose proof(Bounds b len(or_introl(or_introl(or_introl R))));unfold contained_word in W;lia.
Qed.
End Qz1456.

Module Qz1457.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Definition catalog_scan_writers {F} root (start:state 64 F) (Post:state 64 F->Prop) pl bo updates:=
forall site caller f args body ls rt z v,lreach root start site caller ->calls_here site f args ->
listed_builder_call updates f=true ->entry_call caller f args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->Post caller ->
Post z /\forall a,system_early_catalog_cells pl bo a ->memory z a=memory caller a.
Lemma catalog_scan_frame_calls {F} root (start orig:state 64 F) Post pl bo updates:
(forall x y,state_frame y=state_frame x ->Post x ->Post y) ->
catalog_scan_writers root start Post pl bo updates ->
lexical_frame_calls root start (fun st=>Post st /\forall a,system_early_catalog_cells pl bo a ->memory st a=memory orig a)(listed_builder_call updates).
Proof.
intros Frame W site caller f args body ls rt At Call Allowed Entry z v Run (Layout & Old).
destruct(W site caller f args body ls rt z v At Call Allowed Entry Run(Frame (state_frame caller)caller eq_refl Layout))as(Next & Keep).
split;[exact(Frame z (state_frame z) eq_refl Next)|intros a Field;exact(eq_trans(Keep a Field)(Old a Field))].
Qed.
End Qz1457.

Module Qz1458.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Import Qz143c Qz662.
Import Qz184 Qzd4 Qz153.
Definition indexed_row_key {F}(s:state 64 F) tab key:Prop:=
exists i count keys stride ord leaf,leaf_table_slot s tab 24 count /\w2n i<w2n count /\
leaf_table_slot s tab 32 keys /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 48 ord /\
memory s(order_slot ord i)=Word leaf /\key=(keys+leaf*stride)%w.
Lemma indexed_row_key_owned {F}(s:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
owned_query(table_bytes r)(instance_segments r)key.
Proof.
intros R(i & count & keys & stride & ord & leaf & (_ & C) & I & (_ & K) & (_ & S) & (_ & O) & L & ->).
destruct(reusable_group_member_source_view s hp r R s eq_refl (fun _ _ _ _ _=>eq_refl))as(c & (_ & C') & Rows).
rewrite C in C';injection C' as <-.
destruct(Rows i I)as(ks & st & ord' & leaf' & (_ & K') & (_ & S') & (_ & O') & L' & Q).
rewrite K in K';injection K' as <-;rewrite S in S';injection S' as <-;rewrite O in O';injection O' as <-.
rewrite L in L';injection L' as <-;exact Q.
Qed.
Lemma indexed_peer_query {F}(s:state 64 F)hp (owns:word 64->N->Prop) peers dst src key:
reusable_instance_ready s hp src ->List.In src peers ->table_bytes src=table_bytes dst ->
indexed_row_key s(table_address src)key ->
owned_query(table_bytes dst)(other_segments owns peers)key.
Proof.
intros R I <- Row;destruct(indexed_row_key_owned s hp src key R Row)as(Fit & Q).
split;[exact Fit|intros a X;destruct(Q a X)as(b & n & Seg & Cell);exists b,n;split;[right;exists src;auto|exact Cell]].
Qed.
End Qz1458.

Module Qz1459.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Import Qz143c Qz662.
Import Qz184 Qzd4 Qz153.
Import Qz1458.
Import lemmas.
Import Qze99 Qze96 Qz4a.
Lemma indexed_row_key_frame {F}(s t:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
indexed_row_key t(table_address r)key.
Proof.
intros(Base & Width & Wide & Rep)(i & count & keys & stride & ord & j & C & I & K & S & O & L & ->) Dom Keep.
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Head).
destruct Rep as(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _).
destruct Lay as((_ & _ & _) & _ & _ & Pc & _ & _ & _ & _ & _ & Count & Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as <-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact V|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia) C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia) K)|split;[exact(Slot 8 _ ltac:(lia) S)|split;[exact(Slot 48 _ ltac:(lia) O)|split;[|reflexivity]]]]]].
rewrite Keep;[exact L|]. unfold order_slot;rewrite Eq,<-(n2w_w2n i) at 1;rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import panProps.
Import Qz6a1.
End Qz1459.

Module Qz145a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Import extra.
Import panLang.
Import Qz1456 Qz1457 Qz101e Qz2ac.


Lemma inner_lookup_parameters (table:fmap funname(list(varname*shape)*(prog 64*shape))) f p body (ls:fmap varname(v 64)) rt:
FLOOKUP table f=Some([(strlit "key_len",One);(strlit "cap",One)],(p,One)) ->
lookup_code table f [ValWord(n2w 32);ValWord(n2w 8)]=Some(body,(ls,rt)) ->
body=p /\FLOOKUP ls(strlit "key_len")=Some(ValWord(n2w 32)) /\FLOOKUP ls(strlit "cap")=Some(ValWord(n2w 8)).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool;[|discriminate].
intros [= -> <- _];split;[reflexivity|split];vm_compute;reflexivity.
Qed.
End Qz145a.

Module Qz145b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Import extra.
Import panLang.
Import Qz1456 Qz1457 Qz101e Qz2ac.
Import Qz6a1 Qz1458 Qz1459 Qz145a Qz679 Qze97 Qz4f.
Definition allocate_merge_inner:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Lemma merge_inner_allocation_frame {F}(s t:state 64 F)hp r key:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
indexed_row_key s(table_address r)key ->evaluate(allocate_merge_inner,s)=(None,t) ->
indexed_row_key t(table_address r)key /\(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\forall name,name<>strlit "binner" ->FLOOKUP(locals t)name=FLOOKUP(locals s)name.
Proof.
intros M H Fit R Key Run.
destruct(returning_local_call s t (Some(strlit "binner")) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & _).
split.
- change(indexed_row_key (state_frame t)(table_address r)key);rewrite Frame.
apply(indexed_row_key_frame s mid hp r key R Key (proj1(evaluate_invariants _ _ _ _ Body)));exact(constructor_heap_prefix (set_locals ls(dec_clock s)) mid hp rv M H Fit Body).
- split;[intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(constructor_heap_prefix (set_locals ls(dec_clock s)) mid hp rv M H Fit Body a Bound)|].
intros name Ne;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz145b.

Module Qz145c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Import extra.
Import panLang.
Import Qz1456 Qz1457 Qz101e Qz2ac.
Import Qz6a1 Qz1458 Qz1459 Qz145a Qz679 Qze97 Qz4f.
Import Qz145b Qz1011 Qzd4 Qz184 Qz4a.
Definition publish_merge_inner:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Lemma merge_miss_reaches_publication {F}(s t:state 64 F)site args:
lreach(Seq allocate_merge_inner publish_merge_inner)s site t ->calls_here site(strlit "htab_set")args ->
evaluate(allocate_merge_inner,s)=(None,t).
Proof.
intros R Call;destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
- destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q1 & u1 & Step & _)];[subst site;destruct Call as[Bad _];discriminate Bad|inversion Step].
- destruct(lreach_first _ _ _ _ Tail)as[(_ & Eq)|(q1 & u1 & Step & _)];[subst;assumption|inversion Step].
Qed.
Theorem merge_miss_row_at_setter {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->gas_cell s bs 32=Word dst ->gas_cell s tx 32=Word(table_address r) ->
has_word s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
indexed_row_key s(table_address r)key ->
lreach(Seq allocate_merge_inner publish_merge_inner)s site t ->calls_here site(strlit "htab_set")args ->
has_word t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
gas_cell t bs 32=Word dst /\gas_cell t tx 32=Word(table_address r) /\indexed_row_key t(table_address r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(merge_inner_allocation_frame s t hp r key M H Fit R Key(merge_miss_reaches_publication s t site args At Call))as(Row & Keep & Loc).
split;[unfold has_word;rewrite Loc by discriminate;exact Bind|split;[rewrite Loc by discriminate;exact Item|]].
split;[unfold gas_cell;rewrite Keep;[exact D|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[unfold gas_cell;rewrite Keep;[exact S|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|exact Row].
Qed.
End Qz145c.

Module Qz145d.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Import Qz143c Qz662.
Theorem mixed_ordered_insertion {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall x,query_words key(table_bytes dst)x ->exists b len,other_segments owns(pre++post)b len /\contained_word b len x) ->
w2n key+table_bytes dst<=dimword 64 ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->instance_ready s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
instance_ready t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(insert_block_row_with_reusable_peers s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz145d.

Module Qz145e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17c Qz6a3.
Lemma inner_constructor_journal_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) && keeps_key key field_constructors(function_body guestFn_htab_new))[strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Definition named_inner_constructor name:prog 64:=Call(Some(Some(Local,name),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Theorem named_inner_group {F}(s t:state 64 F)name hp owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
reusable_instance_group s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(named_inner_constructor name,s)=(None,t) ->
(forall k,k<>name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall k,List.In k [strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\ exists top dst,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
has_word t name hp /\table_address dst=hp /\table_bytes dst=32 /\table_stride dst=32 /\
instance_ready t top dst /\(forall r,List.In r peers ->table_address r<>hp) /\
reusable_instance_group t top owns(dst::peers).
Proof.
intros M H Base Fit Al G Bounds Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(returned_record_constructor en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Body)as(-> & top & New).
assert(After:created_table t hp top 32 32)by(change(created_table(state_frame t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr & A & Span & Empty).
set(spec:=Build_record_table 0 32 32 8).
destruct(empty_row_instance t hp top spec Base ltac:(unfold spec,row_compatible;vm_compute;intuition congruence) Empty)as(dst & Addr & Size & Stride & Ready).
assert(Older:forall r,List.In r peers ->forall b n,instance_segments r b n ->w2n b+n<=w2n hp).
{ intros r In b n Seg;destruct(proj1(proj1 G r In))as(L & W & Wide & Rep);exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b n Seg))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:reusable_instance_group t top owns peers).
{ apply(runtime_group_data_frame s t hp top owns peers G ltac:(lia) Dom Byte);intros r b n a I Seg Cell.
change(memory(state_frame t)a=memory s a);rewrite Frame;apply(constructor_heap_prefix en mid hp _ M H Fit Body).
pose proof(Older r I b n Seg);unfold contained_word in Cell;lia. }
split;[intros k Ne;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split.
{ intros k I;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)inner_constructor_journal_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed (_,en)(proj1 M) Checked _ _ Body). }
split;[intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Frame;exact(constructor_heap_prefix en mid hp _ M H Fit Body x Cell)|].
exists top,dst;refine(conj Ptr(conj A(conj Span(conj _(conj Addr(conj Size(conj Stride(conj Ready(conj _ _))))))))).
- unfold has_word;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros r In Eq;pose proof(Older r In (table_address r)88(or_introl(conj eq_refl eq_refl)))as End;rewrite Eq in End;lia.
- split.
+ intros r [<-|In];[|exact(proj1 Old r In)]. split.
* destruct Ready as(L & W & Wide & Rep);exact(conj L(conj W(conj Wide(fresh_contents_reusable _ _ _ _ _ _ Rep)))).
* intros b n c k Owned Seg;pose proof(instance_span t top dst c k Ready Seg)as Bound;rewrite Addr in Bound;specialize(Bounds b n Owned);left;lia.
+ intros r q [<-|Ir] [<-|Iq] Ne;try contradiction;[| |exact(proj2 Old r q Ir Iq Ne)].
* intros b n c k S Q;pose proof(Older q Iq b n S);pose proof(instance_span t top dst c k Ready Q)as Bound;rewrite Addr in Bound;left;lia.
* intros b n c k S Q;pose proof(Older r Ir c k Q);pose proof(instance_span t top dst b n Ready S)as Bound;rewrite Addr in Bound;right;lia.
Qed.
End Qz145e.

Module Qz145f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145e.
Theorem merge_allocates_separated_inner {F}(s t:state 64 F)hp owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
reusable_instance_group s hp owns peers ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
evaluate(allocate_merge_inner,s)=(None,t) ->
exists top dst,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
has_word t(strlit "binner")hp /\table_address dst=hp /\table_bytes dst=32 /\table_stride dst=32 /\
instance_ready t top dst /\(forall r,List.In r peers ->table_address r<>hp) /\
reusable_instance_group t top owns(dst::peers).
Proof. intros M H B Fit A Gr Bounds Run;exact(proj2(proj2(proj2(named_inner_group s t(strlit "binner")hp owns peers M H B Fit A Gr Bounds Run)))). Qed.
End Qz145f.

Module Qz1460.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Import extra.
Import panLang.
Import Qz1456 Qz1457 Qz101e Qz2ac.
Import Qz6a1 Qz1458 Qz1459 Qz145a Qz679 Qze97 Qz4f.
Import Qz145b Qzd4 Qz184 Qz4a.
Import Qz145c Qz682 Qz629 Qz1011.

Definition miss_arm:prog 64:=Seq allocate_merge_inner publish_merge_inner.
Definition get_inner_cont:prog 64:=Dec(strlit "binner")One(panLang.Const(n2w 0))
(Seq(If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])).
Definition get_outer_entry:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]get_inner_cont.
Lemma lookup_to_publication {F}(s t:state 64 F)site args:
code s=guest_table ->lreach get_outer_entry s site t ->calls_here site(strlit "htab_set")args ->
exists mid,state_frame mid=state_frame s /\
(forall k,k<>strlit "m" ->k<>strlit "binner" ->FLOOKUP(locals mid)k=FLOOKUP(locals s)k) /\
lreach miss_arm mid site t.
Proof.
intros C At Call;unfold get_outer_entry in At.
destruct(lreach_first _ _ _ _ At)as[(EQ & _)|(q & u & E & Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with H:Qz81.entry_call s _ _ _ _ _|-_=>destruct H as(vs & Args & Lookup & Tick) end.
rewrite C in Lookup;lookup_merge_table_body Lookup (function_body guestFn_htab_get).
match goal with B:evaluate(function_body guestFn_htab_get,?en)=(Some(panSem.Return _),?z)|-_=>pose proof(get_return_frame en z _ C B)as Frame end.
unfold get_inner_cont in Tail;destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & d & Edge & From)];[subst site;contradiction|].
inversion Edge;subst.
destruct(lreach_first _ _ _ _ From)as[(EQ & _)|(q & w & Branch & Last)];[subst site;contradiction|].
inversion Branch;subst.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Last Call)as Bad;change(List.In args [])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Last)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(negb _)in End.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ End Call)as Bad;change(List.In args [])in Bad;exact Bad. }
lazymatch type of End with lreach _ ?mid _ _=>exists mid end;split;[exact Frame|split;[|exact End]].
intros k N1 N2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz1460.

Module Qz1461.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Import extra.
Import panLang.
Import Qz1456 Qz1457 Qz101e Qz2ac.
Import Qz6a1 Qz1458 Qz1459 Qz145a Qz679 Qze97 Qz4f.
Import Qz145b Qz1011 Qzd4 Qz184 Qz4a.
Import Qz1460 Qz145c Qze98.
Lemma merge_ready_across_frame {F}(s t:state 64 F)hp r:
state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros Frame(Base & Width & Wide & Rep);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep(N.le_refl _)Width eq_refl
(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame));intros b n cell Seg W;exact(f_equal (fun m=>m cell)(f_equal (@memory 64 F)Frame)).
Qed.
Theorem merge_lookup_row_at_setter {F}(s t:state 64 F)hp r key value bs tx dst site args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->gas_cell s bs 32=Word dst ->gas_cell s tx 32=Word(table_address r) ->
has_word s(strlit "bouter")dst ->FLOOKUP(locals s)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) ->
indexed_row_key s(table_address r)key ->
lreach get_outer_entry s site t ->calls_here site(strlit "htab_set")args ->
has_word t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
gas_cell t bs 32=Word dst /\gas_cell t tx 32=Word(table_address r) /\indexed_row_key t(table_address r)key.
Proof.
intros M H Fit R B T D S Bind Item Key At Call.
destruct(lookup_to_publication s t site args (proj1 M) At Call)as(mid & Frame & Loc & Reach).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact M).
assert(Hm:heap_ptr_at mid hp)by(change(heap_ptr_at(state_frame mid)hp);rewrite Frame;exact H).
assert(Dm:gas_cell mid bs 32=Word dst)by(change(gas_cell(state_frame mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:gas_cell mid tx 32=Word(table_address r))by(change(gas_cell(state_frame mid)tx 32=Word(table_address r));rewrite Frame;exact S).
assert(Row:indexed_row_key mid(table_address r)key)by(change(indexed_row_key(state_frame mid)(table_address r)key);rewrite Frame;exact Key).
refine(merge_miss_row_at_setter mid t hp r key value bs tx dst site args Mm Hm Fit(merge_ready_across_frame s mid hp r Frame R) B T Dm Sm _ _ Row Reach Call).
all:unfold has_word in *;rewrite Loc by discriminate;assumption.
Qed.
End Qz1461.

Module Qz1462.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Import Qz143c Qz662.
Import Qz184 Qzd4 Qz153.
Import Qz1458.
Lemma classified_row_keys {F}(s:state 64 F) tab P:
classified_rows s tab P ->classified_rows s tab(indexed_row_key s tab).
Proof.
intros(c & C & Rows);exists c;split;[exact C|intros i I].
destruct(Rows i I)as(ks & str & ord & j & K & S & O & L & _).
exists ks,str,ord,j;split;[exact K|split;[exact S|split;[exact O|split;[exact L|]]]].
exists i,c,ks,str,ord,j;auto 8.
Qed.
End Qz1462.

Module Qz1463.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1396 Qz1431 Qz1434 Qz10d0 Qz628 Qz5ff Qze97 Qzf0d Qz159 Qz118c Qz1144 Qz184 Qz140e Qze3 Qz54 Qz18 Qz1e Qz3 Qz5 Qze1 Qz81 Qz1 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1435 Qz1442 Qz1032 Qzcc3 Qzd62 Qz8b7 Qzd65.
Import Qz1455 Qz1010 Qz1454 Qz31e Qz6fe.
Import extra.
Import panLang.
Import Qz1456 Qz1457 Qz101e Qz2ac.
Import Qz6a1 Qz1458 Qz1459 Qz145a Qz679 Qze97 Qz4f.
Import Qz145b Qzd4 Qz184 Qz4a.
Import Qz145c Qz682 Qz629 Qz1011.

Import Qz1460 Qz1461 Qz1462 Qz65a Qz143a Qz658 Qz657 Qzef Qz14b Qz1458.
Import list.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Definition merge_item_guard:exp 64:=Cmp asm.NotEqual(RField 0(Var Local(strlit "s")))(panLang.Const(n2w 0)).
Definition merge_item_tail:prog 64:=Seq(If merge_item_guard get_outer_entry Skip)
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])).
Definition merge_iteration:prog 64:=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "outer");Var Local(strlit "i")]merge_item_tail.


Lemma merge_item_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz81.entry_call x(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]body ls rt ->
body=item_body /\exists aw i,has_word x(strlit "outer")aw /\FLOOKUP ls(strlit "t")=Some(ValWord aw) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C (vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "outer"))as[a|]eqn:A in Args;[|discriminate Args].
destruct(FLOOKUP(locals x)(strlit "i"))as[i|]eqn:I in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[aw ->]end.
match goal with H:snd (_,One)=shape_of i |- _=>destruct(shaped_one i(eq_sym H))as[ord ->]end.
split;[reflexivity|exists aw,ord;exact(conj A(conj eq_refl eq_refl))].
Qed.
Lemma iteration_reaches_lookup {F}(s t:state 64 F)site args:
lreach merge_item_tail s site t ->calls_here site(strlit "htab_set")args ->
(exists w,eval s merge_item_guard=Some(ValWord w) /\w<>n2w 0) /\lreach get_outer_entry s site t.
Proof.
intros R Call;unfold merge_item_tail in R.
destruct(lreach_first _ _ _ _ R)as[(EQ & _)|(q & u & E & Tail)];[subst site;contradiction|].
inversion E;subst.
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Tail Call)as Bad;change(List.In args [])in Bad;exact Bad. }
destruct(lreach_first _ _ _ _ Tail)as[(EQ & _)|(q & v & Step & End)];[subst site;contradiction|].
inversion Step;subst;destruct(bool_decide(w=n2w 0))eqn:B in End;cbn[negb]in End.
- exfalso;pose proof(allcalls_reach _ _ _ _ _ _ End Call)as Bad;change(List.In args [])in Bad;exact Bad.
- split;[exists w;split;[assumption|intro Eq;unfold bool_decide in B;destruct(decide _);congruence]|exact End].
Qed.
End Qz1463.

Module Qz1464.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Definition indexed_inner_values {F}(s:state 64 F)r sources:=
forall i count leaf v,leaf_table_slot s(table_address r)24 count ->w2n i<w2n count ->
memory s(order_slot(array_order(table_arrays_at r))i)=Word leaf ->
memory s(node_field_word(array_nodes(table_arrays_at r))leaf(n2w 8))=Word v ->
exists src,List.In src sources /\table_address src=v /\table_bytes src=32.
End Qz1464.

Module Qz1465.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Definition storage_outer_publication:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local(strlit "outer");Var Local(strlit "addr");Var Local(strlit "inner")].


Definition storage_constructor_stmt:prog 64:=Call(Some(Some(Local,strlit "inner"),None))(strlit "htab_new")[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition storage_write_miss:=Seq storage_constructor_stmt storage_outer_publication.
End Qz1465.

Module Qz1466.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Definition registered_storage_table (sources:list table_instance) (v:word64):=exists src,List.In src sources /\table_address src=v /\table_bytes src=32.
Lemma indexed_values_of_terminals {F}(s:state 64 F)hp r sources:
truncate_row s hp r ->
owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w(registered_storage_table sources) ->
indexed_inner_values s r sources.
Proof.
intros (Ready & Shape) Owned i count leaf v Count Lt Slot Value.
destruct Shape as[Empty|(pos & next & live & tag & slots & root & Pos & Row)].
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & _ & Bound & Rows).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & C) & _);rewrite(proj2 Count)in C;injection C as <-.
destruct Rows as[(E & _)|(Pos & root & tag & Index & _)];[rewrite E in Lt;change(w2n i<0)in Lt;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Live & _) & _).
unfold root_known_empty in Empty;rewrite Empty in Root;injection Root as <-;specialize(Bound _ Live);change(0<0<w2n next)in Bound;lia.
- pose proof(row_records s r pos next live tag slots root _ _ Row Owned)as Records.
destruct Row as(_ & _ & _ & _ & _ & Bound & (Index & _ & Entries) & _).
destruct Index as(_ & _ & _ & (_ & C) & _ & _ & _ & (Tree & _) & _).
rewrite(proj2 Count)in C;injection C as <-.
destruct(Entries i Lt)as(j & Select & Live & Tag & _);rewrite Slot in Select;injection Select as <-.
apply(Records leaf v (Bound _ Live));[rewrite <-Tag;exact(proj1(proj1(Tree _ Live)))|exact Value].
Qed.
End Qz1466.

Module Qz1467.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Theorem publish_registered_table {F}(s t:state 64 F)hp outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top row,(row=outer /\top=hp \/exists nodes order,row=relocated_row outer hp nodes order /\heap_ptr_at t top /\aligned 3 top) /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Ready H Al Fit Key M T K V Width (ns & next & N & End & Rows) Run.
assert(Old:owned_terminal_table s(table_address outer)bits(registered_storage_table(src::prior))).
{ exists ns,next;refine(conj N(conj End _));intros i v I Tag Val;destruct(Rows i v I Tag Val)as(r & In & Ptr & Wide);exists r;exact(conj(or_intror In)(conj Ptr Wide)). }
assert(New:registered_storage_table(src::prior)(table_address src))by(exists src;exact(conj(or_introl eq_refl)(conj eq_refl Width))).
destruct Key as[Empty|Key].
{ destruct(empty_linked_set s t hp outer(Word(table_address src))ret(proj1 Ready)Empty M T V Run)as(_ & R).
pose proof(empty_set_terminals s t hp outer _ ret _ (proj1 Ready)Empty M T V New Old Run)as Post.
exists hp,outer;exact(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post(indexed_values_of_terminals t hp outer _ R Post)))). }
destruct(valued_set_resident_key s t hp outer key(table_address src)ret (registered_storage_table(src::prior))
Ready H Al Fit Key M T K V New Old Run)as([R|(nodes & order & top & P & A & R)] & Post).
- exists hp,outer;refine(conj(or_introl(conj eq_refl eq_refl))(conj R(conj Post _)));exact(indexed_values_of_terminals t hp outer _ R Post).
- exists top,(relocated_row outer hp nodes order);split;[right;exists nodes,order;auto|].
refine(conj R(conj Post _));exact(indexed_values_of_terminals t top _ _ R Post).
Qed.
Theorem remove_registered_table {F}(s t:state 64 F)hp outer sources ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->owned_terminal_table s(table_address outer)bits(registered_storage_table sources) ->
code s=guest_table ->has_word s(strlit "t")(table_address outer) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp outer /\owned_terminal_table t(table_address outer)bits(registered_storage_table sources) /\indexed_inner_values t outer sources.
Proof.
intros bits Row Values C T Run;destruct(valued_delete s t hp outer ret _ Row Values C T Run)as(R & V).
exact(conj R(conj V(indexed_values_of_terminals t hp outer sources R V))).
Qed.
End Qz1467.

Module Qz1468.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Definition named_jset target query val:prog 64:=Call(Some(None,None))(strlit "jset")[Var Local target;Var Local query;Var Local val].
Lemma named_jset_run {F}(s t:state 64 F)r value key target query val:
mapped s ->has_word s target(table_address r) ->has_word s query key ->has_word s val value ->
evaluate(named_jset target query val,s)=(None,t) ->
exists en fin rv,state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word en(strlit "t")(table_address r) /\has_word en(strlit "key")key /\has_word en(strlit "value") value /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & rv & fin & Entry & Body & Frame & _).
pose proof Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qz1468.

Module Qz1469.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzc20 Qz8f9 Qz1468 Qz74 Qz51 Qz1c6 Qz67.
Definition value_publication:=named_jset(strlit "inner")(strlit "key")(strlit "v").
Definition value_store:prog 64:=Store(Var Local(strlit "v"))(Var Local(strlit "value")).
Definition value_publication_tail:prog 64:=DecCall(strlit "v")One(strlit "alloc")[panLang.Const(n2w 32)]
(Seq value_store(Seq value_publication(panLang.Return(panLang.Const(n2w 0))))).


Lemma value_publication_prefix {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & _ & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
End Qz1469.

Module Qz146a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz10bf Qze98.
Theorem journal_preserves_outer_registry {F}(s t:state 64 F)hp log outer inner prior key value ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->reusable_instance_ready s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->apart_from(fun b n=>b=log /\n=journal_bytes)inner ->
apart_from(instance_segments outer)inner ->mapped s ->has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\truncate_row t top outer /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Owned Run.
destruct(returning_jset_writer _ s s t hp log _ key value ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall r,reusable_instance_ready s hp r ->apart_from(fun b n=>b=log /\n=journal_bytes)r ->
forall b len x,instance_segments r b len ->contained_word b len x ->memory en x=memory s x).
{ intros r (B & W & Wide & Rep) Away b len x Seg Cell;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg);
pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg);apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(Ready:reusable_instance_ready en next inner).
{ pose proof Inner as(B & W & Wide & Rep);refine(conj B(conj W(conj Wide _)));exact(reusable_contents_frame s en hp next _ _ _ (table_lanes inner)_ Rep(proj1 Grow)W eq_refl Dom Byte(Old inner Inner Inside)). }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Keep:forall b n x,instance_segments outer b n ->contained_word b n x ->memory t x=memory s x).
{ intros b len x Seg Cell;change(memory(state_frame t)x=memory s x);rewrite Frame;transitivity(memory en x);[|exact(Old outer(proj1 Row)Outside b len x Seg Cell)].
apply(separated_row_set_word en fin next inner key value rv x Ready P(proj2 Grow)Me Te Ke Ve SetRun).
pose proof(proj1 Row)as(Base & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(L & Size & High);exists b,len.
refine(conj L(conj Size(conj _(conj(proj1(apart_as_segments _ _)Apart b len Seg)Cell))));lia. }
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq);rewrite Pt in Pq;injection Pq as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(raise_row_bound t hp top outer(truncate_row_segments s t hp outer Row D B Keep)ltac:(lia))as R.
pose proof(owned_terminal_segments s t hp outer bits _ Row D Keep Owned)as O.
exists top;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
assert(Span:w2n hp<=w2n top<=w2n heap_limit)by lia;exact(conj Aq(conj Span(conj R(conj O(indexed_values_of_terminals t top outer prior R O))))).
Qed.
End Qz146a.

Module Qz146b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz17c Qz6a3.
Import Qz145e Qz515 Qzd4.
Lemma named_inner_constructor_count {F}(s t:state 64 F)name hp:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
evaluate(named_inner_constructor name,s)=(None,t) ->leaf_table_slot t hp 24(n2w 0).
Proof.
intros M H Base Fit Al Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
destruct(returned_record_constructor en mid hp 32 32 4 rv M H Base Fit Al ltac:(vm_compute;reflexivity) eq_refl eq_refl Body)as(-> & top & New).
assert(After:created_table t hp top 32 32)by(change(created_table(state_frame t)hp top 32 32);rewrite Frame;exact New).
destruct After as(Ptr & A & Span & Empty).
destruct Empty as(ks & ns & ord & half & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _) & _);exact Count.
Qed.
End Qz146b.

Module Qz146c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.


Import Qzc20 Qz8f9 Qz1468 Qz74 Qz51 Qz1c6 Qz67.
Import Qz1469 Qz146b.
Import Qz1465 Qz145e Qz17c Qzd54 Qz6ad.
Definition storage_selection_guard:exp 64:=Cmp asm.Equal (RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition storage_selection:prog 64:=If storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))).
Definition storage_selection_and_write:=Seq storage_selection value_publication_tail.


Import Qz68b Qz1466 Qzebc Qzeed Qz11a9 Qz11ab.
End Qz146c.

Module Qz146d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.


Import Qzc20 Qz8f9 Qz1468 Qz74 Qz51 Qz1c6 Qz67.
Import Qz1469 Qz146b.
Import Qz1465 Qz145e Qz17c Qzd54 Qz6ad.
Import Qzd6a Qz906 Qz146c Qz4d Qz143c.
Definition initial_inner_lookup:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]
(Dec(strlit "inner")One(panLang.Const(n2w 0))storage_selection_and_write).
End Qz146d.

Module Qz146e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.


Import Qzc20 Qz8f9 Qz1468 Qz74 Qz51 Qz1c6 Qz67.
Import Qz1469 Qz146b.
Import Qz1465 Qz145e Qz17c Qzd54 Qz6ad.
Import Qzd6a Qz906 Qz146c Qz4d Qz143c.
Import Qz146d Qz1466 Qzebc Qz11ab Qz68b Qz67e Qzef.
Lemma registered_storage_lookup {F}(s t:state 64 F)hp outer prior addr ret:
mapped s ->truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
exists en fin,state_frame en=state_frame s /\state_frame t=state_frame fin /\
(forall k,k<>strlit "inner" ->k<>strlit "m" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\
(eval en storage_selection_guard=Some(ValWord(n2w 1)) \/exists src,List.In src prior /\table_bytes src=32 /\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)])).
Proof.
intros M Row Owned T Addr Run;unfold initial_inner_lookup in Run.
destruct(binding_returns_to_frame _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs & b & ls & rt & val & z & last & Args & Look & _ & Get & _ & Rest & Exit).
assert(Sh:shape_of val=Comb[One;One]).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate,Get in Run;destruct(_ && _)%bool eqn:G in Run;[|discriminate Run];apply Bool.andb_true_iff in G as[G1 G2];apply bool_decide_spec in G1,G2;congruence. }
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,Addr;rewrite T,Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(start:=x)in Get end.
pose proof(get_return_frame start z _ (proj1 M)Get)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & fin & V & Body & ->);injection V as <-.
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin;refine(conj Frame(conj Exit(conj _(conj Body _)))).
- intros k N1 N2;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- assert(Name:FLOOKUP(locals en)(strlit "m")=Some val)by(unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(lookup_return_value start z val Get)as[E|(u & x & _ & _ & E)].
+ left;cbn[storage_selection_guard eval];rewrite Name,E;reflexivity.
+ right;destruct(shaped_pair val Sh)as(flag & value & Pair);pose proof E as Both;rewrite Pair in Both;injection Both as Flag Value;subst x.
assert(Found:evaluate(function_body guestFn_htab_get,start)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord value])),z))by(rewrite <-E;exact Get).
destruct(outer_hit_owned start z (table_address outer)addr value _ (proj1 M)eq_refl eq_refl
(linked_outer_values s hp outer _ _ eq_refl Row Owned)Found)as(src & I & Id & Width).
exists src;split;[exact I|split;[exact Width|rewrite Name,Id;congruence]].
Qed.
End Qz146e.

Module Qz146f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.


Import Qzc20 Qz8f9 Qz1468 Qz74 Qz51 Qz1c6 Qz67.
Import Qz1469 Qz146b.
Import Qz1465 Qz145e Qz17c Qzd54 Qz6ad.
Import Qzd6a Qz906 Qz146c Qz4d Qz143c.
Import Qz146d Qz1466 Qzebc Qz11ab Qz68b Qz67e Qzef.
Definition storage_outer_load:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Definition storage_account_check:exp 64:=Cmp asm.Equal(Var Local(strlit "a"))(panLang.Const(n2w 1)).
Definition checked_storage_lookup:prog 64:=Seq(If storage_account_check(Raise(strlit "StateErr")(panLang.Const(n2w 3)))Skip)
(Dec(strlit "outer")One storage_outer_load initial_inner_lookup).
End Qz146f.

Module Qz1470.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Definition storage_query_at {F}(s:state 64 F)hp r key:=
root_known_empty s(table_address r) \/resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r).
Lemma storage_query_at_frame {F}(s t:state 64 F)hp r key:state_frame t=state_frame s ->storage_query_at s hp r key ->storage_query_at t hp r key.
Proof. intros E [Z|Q];[left;change(root_known_empty(state_frame t)(table_address r));rewrite E;exact Z|right;exact Q]. Qed.
Definition storage_update_entry {F}(s:state 64 F)ts hp log outer prior addr key owns peers:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 32(table_address outer) /\
sourceBase<=w2n hp /\aligned 3 hp /\reusable_instance_group s hp owns(outer::peers) /\(forall b n,owns b n ->w2n b+n<=w2n hp) /\owns log journal_bytes /\
storage_query_at s hp outer addr /\truncate_row s hp outer /\heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\w2n log+journal_bytes<=dimword 64 /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall src,List.In src prior ->truncate_row s hp src /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments outer)src /\storage_query_at s hp src key) /\
owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior).
End Qz1470.

Module Qz1471.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e.
Import Qzebd Qz11a1 Qz10e4.
Lemma empty_storage_registry {F}(s:state 64 F)hp r:
instance_ready s hp r ->leaf_table_slot s(table_address r)24(n2w 0) ->
truncate_row s hp r /\root_known_empty s(table_address r) /\
owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w(registered_storage_table []).
Proof.
intros R Z;pose proof R as(B & W & Wide & Min & Ak & An & Ao & End & Shape).
destruct Shape as[(Lay & Head & Empty)|(pos & next & ((Lay & _) & _) & Range & Twice)].
2:{ destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _);rewrite(proj2 Z)in Count;injection Count as <-;change(w2n next=2*0)in Twice;lia. }
split;[exact(conj(fresh_instance_is_reusable s hp r R)(or_introl Empty))|split;[exact Empty|]].
exists(array_nodes(table_arrays_at r)),(n2w 1).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Nodes & _);refine(conj Nodes(conj(Head 64 _(or_intror(or_introl eq_refl)))_)).
intros i v Bound;change(0<w2n i<1)in Bound;lia.
Qed.
End Qz1471.

Module Qz1472.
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
Import Qz8cb Qz138f Qz138e Qz138d Qz1470 Qz1471 Qzc0c Qzc09 Qzebc Qz11a9 Qz11ab Qz670 Qzc08 Qze97 Qzd57 Qzd52 Qz378 Qz3ab.
Lemma fresh_transaction_allocated_here {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base).
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s Qz8c7.fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base;exact(conj Ptr Ts).
Qed.
Theorem initialized_fresh_storage_registry {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
exists key tx hp outer,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
sourceBase<=w2n key /\aligned 3 key /\w2n key+128<=w2n tx /\w2n tx+72<=w2n(table_address outer) /\
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot t tx 32(table_address outer) /\
table_bytes outer=20 /\heap_ptr_at t hp /\truncate_row t hp outer /\
forall log addr,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n tx ->
storage_update_entry t tx hp log outer [] addr key(fun b n=>b=log /\n=journal_bytes)[].
Proof.
intros M B Site Run;destruct(initialized_storage_key_buffer start s Qz8c7.fresh_tx_call M B eq_refl Site)as(key & Base & Align & Install & _ & before & Hb & Klo & Klim).
destruct(fresh_transaction_allocated_here start s t M B Site Run)as(tx & Ht & Ts);unfold heap_ptr_at in Ht;rewrite Hb in Ht;injection Ht as <-.
destruct(fresh_record_geometry start s t M B Site Run)as(tx & hp & _ & Next & Ts' & Heap & A & Size & Tables).
rewrite Ts in Ts';injection Ts' as <-.
set(spec:=Build_record_table 32 20 24 8).
destruct(ordered_row_member t before _ hp tx_rows spec ltac:(unfold spec;vm_compute;tauto)Tables)as(tab & endp & Low & (Slot & Header & Empty) & Top).
destruct(empty_row_instance t tab endp spec ltac:(lia)ltac:(unfold row_compatible,spec;vm_compute;intuition congruence)Empty)as(outer & Id & Width & Stride & Ready).
pose proof Empty as(ks & ns & ord & half & Layout & _);pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _).
assert(Zero:leaf_table_slot t(table_address outer)24(n2w 0))by(rewrite Id;exact Count).
destruct(empty_storage_registry t endp outer Ready Zero)as(Row & Z & O).
pose proof(raise_row_bound t endp hp outer Row Top)as R.
exists key,before,hp,outer;refine(conj Install(conj Base(conj Align(conj Klo(conj _(conj Ts(conj _(conj Width(conj Heap(conj R _))))))))));[rewrite Id;lia|rewrite Id;exact Slot|].
intros log addr J C Fit.
assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;pose proof(instance_span t endp outer c k Ready D);unfold segment_apart;rewrite Id in *;left;lia. }
assert(G:reusable_instance_group t hp(fun b n=>b=log /\n=journal_bytes)[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)Away)|intros r q [<-|[]][<-|[]];congruence]. }
refine(conj Ts(conj _(conj _(conj A(conj G(conj _(conj(conj eq_refl eq_refl)(conj(or_introl Z)(conj R(conj Heap(conj(proj2 Size)(conj _(conj J(conj C(conj _ O))))))))))))))).
- rewrite Id;exact Slot.
- lia.
- intros b n [-> ->];lia.
- pose proof(w2n_lt before);lia.
- intros src [].
Qed.
End Qz1472.

Module Qz1473.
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
Import Qz8cb Qz138f Qz138e Qz138d Qz1470 Qz1471 Qzc0c Qzc09 Qzebc Qz11a9 Qz11ab Qz670 Qzc08 Qze97 Qzd57 Qzd52 Qz378 Qz3ab.
Import Qz1472 Qz876 Qz6ad Qzd54 Qz32a Qz17c Qz5bf Qz5fb Qze1 Qze3 Qz3ad Qz600.
Local Abbreviation fresh:=Qz8c7.fresh_tx_call.
Lemma fresh_after_state_init_checks:
forallb(cut_entry tail_marker fresh_tx_site safe_before_init)(functions guestAst)=true /\
before_cut tail_marker fresh_tx_site safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker fresh_tx_site safe_before_init fresh=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1473.

Module Qz1474.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Theorem journal_publish_registered_table {F}(s t:state 64 F)hp log outer src prior key ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior).
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)) /\indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact(conj Own Index).
Qed.
End Qz1474.

Module Qz1475.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1378.
Import Qzeef Qz10bf.
Theorem journal_linked_table_frame {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)row) /\
(forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->segment_apart b n log journal_bytes ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,table_address r=table_address outer /\table_bytes r=table_bytes outer /\truncate_row fin top r /\(forall b n,w2n b+n<=w2n hp ->apart_from(fun c len=>c=b /\len=n)outer ->apart_from(fun c len=>c=b /\len=n)r)).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|split;[|auto]]];apply(raise_row_bound fin next top outer);[exact(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj eq_refl(conj eq_refl(conj(raise_row_bound fin next top outer Same More)(fun b n _ D=>D)))).
+ unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(relocated_row_keeps_segment_apart fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r & Id & Width & Done & Disjoint);exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(truncate_row_frame fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(state_frame t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(separated_row_set_word en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(apart_as_segments _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold contained_word in Cell;unfold segment_apart in ApartLog;lia.
Qed.
End Qz1475.

Module Qz1476.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Qz100d Qz17a Qz86 Qz16a Qz1e Qze1 Qz81 Qz5 Qz3 Qz18 Qz7 Qz8f Qz173 Qz4f Qz890.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_copy_keeps_older_words {F}(s t:state 64 F) de se ne dst n:
mapped s ->eval s de=Some(ValWord dst) ->eval s ne=Some(ValWord n) ->
w2n dst+w2n n<=w2n heap_limit ->
evaluate(discard "memcpy"[de;se;ne],s)=(None,t) ->
globals t=globals s /\
forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros Map Destination Length Room Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & last & Args & Lookup & Copy & _ & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Enter:entry_call s(strlit "memcpy")[de;se;ne]body ls sh).
{ exists args;split;[exact Args|split;[exact Lookup|]].
exact(returned_discard_has_clock _ _ _ _ Run). }
pose proof Lookup as CodeLookup;rewrite(proj1 Map)in CodeLookup.
assert(Frame:globals last=globals s).
{ exact(copy_globals_env (strlit "memcpy") eq_refl args body ls sh CodeLookup en last _ (proj1 Map) Copy). }
split;[exact Frame|].
intros a Older.
assert(Avoid:memcpy_avoids s [de;se;ne]a).
{ intros d source len A;cbn[OPT_MMAP]in A;rewrite Destination,Length in A.
destruct(eval s se)as[v|]in A;[injection A as <- _ <-|discriminate A].
assert(w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity).
split;[lia|split;[lia|now left]]. }
pose proof(memcpy_summary s _ body ls sh a (proj1 Map) Enter Avoid)as SeparatedRanges.
assert(Check:table_routine 1(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(table_routine_sound body en a 1 (proj1 Map) SeparatedRanges _ _ _ _ _ Check CodeLookup
en last _ (reached_root _ _) Copy).
Qed.
End Qz1476.

Module Qz1477.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1476 Qz2ef Qz1c6 Qz54 Qze0 Qz81 Qze1 Qz5 Qz3 Qz1 Qz18 Qz7 Qz159 Qz4f Qz67.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alignment.
Import Ast.
Import Qz569 Qz153 Qz156 Qz4a Qz31e.
Definition copied_words {F}(s t:state 64 F)(src dst:word 64) count:Prop:=
forall i,i<count ->memory t(dst+n2w(8*i))%w=memory s(src+n2w(8*i))%w.
Theorem returning_word_copy_allocation {F}(s t:state 64 F) key de se tail hp src count ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->eval s de=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
(forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))se=Some(ValWord src)) ->
evaluate(DecCall key One(strlit "alloc")[de](Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord next)) /\locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u src hp count /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Map Heap Limit Al As Before Cap Len Size Source Run next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(heap_alloc_return (set_locals ls(dec_clock s)) allocated n value (proj1 Map) Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(returning_sequence (discard "memcpy"[Var Local key;se;de]) tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(returning_copy_keeps_older_words before u _ _ _ hp n Mb Destination Length ltac:(lia) Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))))by exact(eq_trans Frame Globals).
rewrite Len in Nval;injection Nval as <-.
assert(Sz:w2n(@n2w 64 (8*count))=8*count)by(rewrite w2n_n2w;apply N.mod_small;lia). change(w2n hp+w2n(@n2w 64(8*count))<=w2n next)in Space;rewrite Sz in Space.
change(w2n next<=w2n heap_limit)in Top.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Domain & _ & Endian & _).
assert(Src:eval before se=Some(ValWord src))by(exact(Source allocated Memory Domain Endian)).
pose proof(order_slots_copy_call before u (Var Local key) se de src hp count (proj1 Mb) Destination Src Length Cap As Al Before
ltac:(pose proof(w2n_lt next);lia) Copy)as Image.
exists u,done_;split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split].
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[exact Gu|split;[rewrite(discard_call_locals _ _ _ _ Copy);reflexivity|split]]].
+ intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
+ split;[|exact(conj TailRun eq_refl)].
intros i I;specialize(Image(n2w i));rewrite w2n_n2w,N.mod_small in Image by lia;specialize(Image I).
rewrite !order_slot_offset,!w2n_n2w,!N.mod_small in Image by lia.
rewrite Image;exact(f_equal(fun m=>m(src+n2w(8*i))%w)Memory).
Qed.
End Qz1477.

Module Qz1478.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qzeeb Qzed5 Qzebc Qze98 Qz10bf Qz670 Qzc06 Qze97 Qzc08 Qz3ab Qz64c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma cache_heap_advance {F}(s:state 64 F)hp next row:
truncate_row s hp row ->w2n hp<=w2n next ->truncate_row s next row.
Proof.
intros((B & Width & Wide & Contents) & Links) Grow;split;[split;[exact B|split;[exact Width|split;[exact Wide|]]]|exact Links].
exact(reusable_contents_frame s s hp next _ _ _ (table_lanes row)_ Contents Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma moved_cache_separation {F}(t:state 64 F)hp stop row nodes ord w:
reusable_instance_ready t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
separated_row_word hp row w ->separated_row_word stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow (base & bytes & Low & Sz & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[exact Sz|split;[lia|split;[|exact Own]]]].
unfold table_outside_segment;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold segment_apart;repeat split;left;lia.
Qed.
End Qz1478.

Module Qz1479.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition cache_copy_arrays:=match function_body guestFn_htab_copy with
|Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ q)))=>q|_=>Skip end.

Theorem returned_cache_header {F}(s t:state 64 F) tab hp cap stride ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 tab ->w2n tab+88<=w2n hp ->
has_word s(strlit "t")tab ->leaf_table_slot s tab 80 (n2w cap) ->leaf_table_slot s tab 8 (n2w stride) ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w 88)in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+88<=w2n next<=w2n heap_limit /\
has_word u(strlit "t")tab /\has_word u(strlit "n")hp /\
has_word u(strlit "nodecap")(n2w cap) /\has_word u(strlit "stride")(n2w stride) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u tab hp 11 /\
evaluate(cache_copy_arrays,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H Lim Al At Older T [Dc C] [Ds S] Run next.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & Rest & ->).
change (eval s (Qz14a.table_arg 80)=Some v) in Read.
rewrite(header_read_at s tab 80 _ T Dc C)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & prior & Read & Body & ->).
set(pre:=set_var(strlit "nodecap")(ValWord(n2w cap))s)in *.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
change (eval pre (Qz14a.table_arg 8)=Some v) in Read.
rewrite(header_read_at pre tab 8 _ Tp Ds S)in Read;injection Read as <-.
set(en:=set_var(strlit "stride")(ValWord(n2w stride))pre)in *.
assert(Te:has_word en(strlit "t")tab)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tp).
destruct(returning_word_copy_allocation en prior (strlit "n")(Const(n2w 88))(Var Local(strlit "t"))
cache_copy_arrays hp tab 11 ret M H Lim Al At Older ltac:(vm_compute;reflexivity) eq_refl
ltac:(intros;reflexivity)
ltac:(intros;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te) Body)
as(u & last & Mu & Hu & Fit & Gu & Lu & Old & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[exact Fit|]]].
assert(Local:has_word u(strlit "t")tab /\has_word u(strlit "n")hp /\
has_word u(strlit "nodecap")(n2w cap) /\has_word u(strlit "stride")(n2w stride)).
{ unfold has_word;rewrite Lu;unfold en,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Tu & Nu & Cu & Su);exact(conj Tu(conj Nu(conj Cu(conj Su(conj Old(conj Image(conj Tail End))))))).
Qed.
End Qz1479.

Module Qz147a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qz7 Qz14a Qz8c Qz50 Qz51 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition copy_component key off size tail:prog 64:=
DecCall key One(strlit "alloc")[size]
(Seq(discard "memcpy"[Var Local key;table_arg off;size])
(Seq(Store(increment(strlit "n")(n2w off))(Var Local key))tail)).

Theorem returned_copy_component {F}(s t:state 64 F) key off size tail hp tab hdr src count ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->w2n hdr+off+8<=w2n hp ->
key<>strlit "t" ->key<>strlit "n" ->has_word s(strlit "t")tab ->has_word s(strlit "n")hdr ->
leaf_table_slot s tab off src ->eval s size=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))size=eval s size) ->
evaluate(copy_component key off size tail,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
locals u=(locals s |+ (key,ValWord hp)) /\memaddrs u=memaddrs s /\
leaf_table_slot u hdr off hp /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a) /\
copied_words s u src hp count /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H L Al As Older Size Fit K J T N [Dom Cell] Len Same Run next.
assert(Read:forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))(table_arg off)=Some(ValWord src)).
{ intros z Mem D B;apply(header_read_at _ tab).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption.
- change(memaddrs z (tab+n2w off)%w);rewrite D;exact Dom.
- change(memory z (tab+n2w off)%w=Word src);rewrite Mem;exact Cell. }
destruct(returning_word_copy_allocation s t key size (table_arg off) _ hp src count ret M H L Al As Older Size Len Same Read Run)
as(x & last & Mx & Hx & Ext & Gx & Lx & Old & Image & Body & End).
destruct(returning_sequence (Store(increment(strlit "n")(n2w off))(Var Local key)) tail x last ret eq_refl Body)
as(u & StoreRun & Rest).
assert(Nx:has_word x(strlit "n")hdr).
{ unfold has_word;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
assert(Kx:has_word x key hp).
{ unfold has_word;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
destruct(stored_word x u _ (Var Local key) _ hp (increment_eval _ _ _ _ Nx) Kx StoreRun)as(D & W & Frame).
destruct(store_keeps_bindings _ _ _ _ StoreRun)as(Lu & Gu).
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
pose proof(proj1(evaluate_invariants _ _ _ _ Rest))as De.
change(memaddrs(state_frame t)=memaddrs s)in Dt;rewrite End in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
exists u,last;split;[exact(mapped_preserved _ _ _ _ StoreRun Mx)|split;[unfold heap_ptr_at;rewrite Gu;exact Hx|]].
split;[exact Ext|split;[congruence|split;[exact Du|split]]].
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ StoreRun));exact D|exact W].
- split;[intros;rewrite Frame by assumption;auto|split;[|exact(conj Rest End)]].
intros i I;rewrite Frame;[apply Image;exact I|intro Eq;apply(f_equal w2n)in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);fold next in Ext;lia);lia].
Qed.
End Qz147a.

Module Qz147b.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import extra.
Import Qz1479 Qz147a Qz16c Qz167 Qz51 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Inductive component := key_array | node_array | order_array.
Definition component_name c:=strlit(match c with key_array=>"keys"|node_array=>"nodes"|order_array=>"order" end).
Definition component_offset c:N:=match c with key_array=>32|node_array=>40|order_array=>48 end.
Definition component_lanes lanes c:N:=match c with key_array=>lanes|node_array=>4|order_array=>1 end.
Definition component_width c:exp 64:=match c with key_array=>Var Local(strlit "stride")|node_array=>Const(n2w 32)|order_array=>Const(n2w 8) end.
Definition component_count cap lanes c:=(cap+1)*component_lanes lanes c.
Fixpoint copy_schedule cs:prog 64:=match cs with []=>panLang.Return(Var Local(strlit "n"))
|c::rest=>copy_component(component_name c)(component_offset c)(grow_amount(strlit "nodecap")(component_width c))(copy_schedule rest) end.
Lemma cache_array_schedule:cache_copy_arrays=copy_schedule[key_array;node_array;order_array].
Proof. reflexivity. Qed.
Definition copy_bindings {F}(s:state 64 F) tab hdr cap lanes:=
has_word s(strlit "t")tab /\has_word s(strlit "n")hdr /\has_word s(strlit "nodecap")(n2w cap) /\has_word s(strlit "stride")(n2w(8*lanes)).
Definition component_before {F}(s:state 64 F)(tab hp:word 64) cap lanes c src:=
leaf_table_slot s tab(component_offset c)src /\aligned 3 src /\w2n src+8*component_count cap lanes c<=w2n hp.
Definition component_effect {F}(s u:state 64 F)hdr hp cap lanes c src:=
let off:=component_offset c in let count:=component_count cap lanes c in
leaf_table_slot u hdr off hp /\copied_words s u src hp count /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a).
Theorem schedule_step {F}(s t:state 64 F) tab hdr hp cap lanes c cs src ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n hdr+88<=w2n hp ->
copy_bindings s tab hdr cap lanes ->component_before s tab hp cap lanes c src ->
evaluate(copy_schedule(c::cs),s)=(Some(panSem.Return ret),t) ->
let count:=component_count cap lanes c in let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\aligned 3 next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
copy_bindings u tab hdr cap lanes /\memaddrs u=memaddrs s /\component_effect s u hdr hp cap lanes c src /\
evaluate(copy_schedule cs,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H Al L Floor (T & Nn & C & S) (Slot & Asrc & Ext) Run count next.
assert(W:eval s(component_width c)=Some(ValWord(n2w(8*component_lanes lanes c))))by(destruct c;[exact S|reflexivity|reflexivity]).
pose proof(growth_amount_named s _ _ _ _ C W)as Length.
replace ((cap+1)*(8*component_lanes lanes c))with(8*count)in Length by(unfold count,component_count;nia).
assert(Max:8*count+32<dimword 64).
{ change(w2n heap_limit)with 2952790016 in L;change(dimword 64)with 18446744073709551616;fold count in Ext;lia. }
destruct(returned_copy_component s t (component_name c)(component_offset c) _ (copy_schedule cs) hp tab hdr src count ret
M H L Al Asrc Ext Max ltac:(destruct c;cbn[component_offset];lia)
ltac:(destruct c;discriminate) ltac:(destruct c;discriminate) T Nn Slot Length
ltac:(intros;destruct c;cbn[grow_amount component_name component_width eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity) Run)
as(u & last & Mu & Hu & Fit & Lu & D & Slot' & Keep & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[apply aligned_align|split;[exact Fit|]]]].
assert(B:copy_bindings u tab hdr cap lanes).
{ unfold copy_bindings,has_word;rewrite Lu;destruct c;cbn[component_name];rewrite !FLOOKUP_UPDATE;auto. }
exact(conj B(conj D(conj (conj Slot'(conj Image Keep))(conj Tail End)))).
Qed.
End Qz147b.

Module Qz147c.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qz147b Qz51 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint array_images {F}(s t:state 64 F)hdr hp cap lanes src cs:Prop:=
match cs with []=>heap_ptr_at t hp |c::rest=>
let count:=component_count cap lanes c in let next:=heap_next hp(n2w(8*count))in
w2n hp+8*count<=w2n next<=w2n heap_limit /\leaf_table_slot t hdr(component_offset c)hp /\
copied_words s t(src c)hp count /\array_images s t hdr next cap lanes src rest end.
Definition outside_updates hdr cs a:=forall c,List.In c cs ->a<>(hdr+n2w(component_offset c):word 64)%w.
Lemma offset_small c:component_offset c+8<=88.
Proof. destruct c;vm_compute;discriminate || reflexivity. Qed.
Lemma offset_distinct c d:component_offset c=component_offset d ->c=d.
Proof. destruct c,d;congruence || discriminate. Qed.
Lemma array_images_transport {F}(s u last t:state 64 F)hdr hp cap lanes src cs:
state_frame t=state_frame last ->
(forall c,List.In c cs ->copied_words s u(src c)(src c)(component_count cap lanes c)) ->
array_images u last hdr hp cap lanes src cs ->array_images s t hdr hp cap lanes src cs.
Proof.

intros Frame;revert hp;induction cs as[|c cs IH];intros hp Src Images;cbn in Images|-*.
- unfold heap_ptr_at;change(FLOOKUP(globals(state_frame t))(strlit "heap_ptr")=Some(ValWord hp));rewrite Frame;exact Images.
- destruct Images as(Fit & Slot & Image & Tail);split;[exact Fit|split].
+ change(leaf_table_slot(state_frame t) hdr (component_offset c) hp);rewrite Frame;exact Slot.
+ split;[intros i I;rewrite (f_equal (fun z=>memory z(hp+n2w(8*i))%w)Frame : memory t(hp+n2w(8*i))%w=memory last(hp+n2w(8*i))%w),Image by exact I;apply(Src c(or_introl eq_refl));exact I|].
apply IH;[intros d D;apply Src;right;exact D|exact Tail].
Qed.
Theorem copy_schedule_images {F}(s t:state 64 F)tab hdr hp cap lanes src cs ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n hdr+88<=w2n hp ->
w2n tab+88<=w2n hdr ->copy_bindings s tab hdr cap lanes ->List.NoDup cs ->
(forall c,List.In c cs ->component_before s tab hdr cap lanes c(src c)) ->
evaluate(copy_schedule cs,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hdr /\array_images s t hdr hp cap lanes src cs /\
forall a,w2n a+8<=w2n hp ->outside_updates hdr cs a ->memory t a=memory s a.
Proof.
revert s t hp;induction cs as[|c cs IH];intros s t hp M H Al L Floor Tab B Dist Sources Run.
- destruct B as(_ & Nn & _);cbn[copy_schedule]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Nn in Run.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;split;[reflexivity|split;[exact H|reflexivity]].
- inversion Dist as[|? ? Fresh NoDup];subst.
pose proof(Sources c(or_introl eq_refl))as(Slot & Asrc & Ext).
destruct(schedule_step s t tab hdr hp cap lanes c cs (src c)ret M H Al L Floor B
(conj Slot(conj Asrc (N.le_trans _ (w2n hdr) (w2n hp) Ext ltac:(lia)))) Run)
as(u & last & Mu & Hu & Au & Fit & Bu & Du & (New & Image & Keep) & Tail & Frame).
set(count:=component_count cap lanes c)in *;set(next:=heap_next hp(n2w(8*count)))in *.
assert(Small:=offset_small c).
assert(Below:forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
{ intros a A;apply Keep;[lia|intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt hp);lia);lia]. }
assert(Src:forall d,List.In d cs ->component_before u tab hdr cap lanes d(src d)).
{ intros d D;destruct(Sources d(or_intror D))as([Dom Cell] & Align & Bound).
split;[split;[rewrite Du;exact Dom|unfold gas_cell;rewrite Below;[exact Cell|pose proof(offset_small d);
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia]]|auto]. }
destruct(IH u last next Mu Hu Au (proj2 Fit) ltac:(lia) Tab Bu NoDup Src Tail)as(R & Images & Old).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(state_frame t)a=memory(state_frame last)a);now rewrite Frame. }
split;[exact R|split].
+ cbn[array_images];fold count next;split;[exact Fit|split].
* destruct New as(D & Written);split.
-- rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-Du;exact D.
-- unfold gas_cell;rewrite Final,Old;[exact Written|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small d).
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia).
apply Fresh;replace c with d by(apply offset_distinct;lia);exact In.
* split.
-- intros i I;rewrite Final,Old;[apply Image;exact I|rewrite frame_slot_offset by(pose proof(w2n_lt next);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small d).
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);lia);lia.
-- eapply array_images_transport;[exact Frame| |exact Images].
intros d In i I;apply Below;destruct(Sources d(or_intror In))as(_ & _ & Bound).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
+ intros a A Apart;rewrite Final,Old;[apply Keep;[exact A|apply Apart;left;reflexivity]|lia|].
intros d In;apply Apart;right;exact In.
Qed.
End Qz147c.

Module Qz147d.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qz1479 Qz147b Qz147c Qz51 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition cache_components:=[key_array;node_array;order_array].
Theorem returned_cache_images {F}(s t:state 64 F)tab hp cap lanes src ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->aligned 3 tab ->w2n hp<=w2n heap_limit ->w2n tab+88<=w2n hp ->
has_word s(strlit "t")tab ->leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w(8*lanes)) ->
(forall c,component_before s tab hp cap lanes c(src c)) ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\array_images s t hp (heap_next hp(n2w 88)) cap lanes src cache_components /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(tab+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Al At L Tab T Cap Str Src Run.
destruct(returned_cache_header s t tab hp cap (8*lanes) ret M H L Al At Tab T Cap Str Run)
as(u & last & Mu & Hu & Fit & Tu & Nu & Cu & Su & Old & Image & Tail & Frame).
set(next:=heap_next hp(n2w 88))in *.
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dl.
change(memaddrs(state_frame t)=memaddrs s)in Dt;rewrite Frame in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
assert(Sources:forall c,List.In c cache_components ->component_before u tab hp cap lanes c(src c)).
{ intros c _;destruct(Src c)as([D Cell] & Align & Ext);split;[split;[rewrite Du;exact D|unfold gas_cell;rewrite Old;[exact Cell|pose proof(offset_small c);
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|auto]. }
rewrite cache_array_schedule in Tail.
assert(Dist:List.NoDup cache_components)by(repeat constructor;cbn;intuition discriminate).
destruct(copy_schedule_images u last tab hp next cap lanes src cache_components ret Mu Hu ltac:(apply aligned_align)
(proj2 Fit)(proj1 Fit) Tab (conj Tu(conj Nu(conj Cu Su))) Dist Sources Tail)as(R & Arrays & Same).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(state_frame t)a=memory(state_frame last)a);now rewrite Frame. }
split;[exact R|split].
- eapply array_images_transport;[exact Frame| |exact Arrays].
intros c In i I;apply Old;destruct(Src c)as(_ & _ & Ext);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split.
+ intros i I I4 I5 I6;rewrite Final,Same;[apply Image;exact I|rewrite frame_slot_offset by(pose proof(w2n_lt next);lia);lia|].
intros c In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small c);rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);lia).
destruct c;cbn[component_offset]in Eq;lia.
+ intros a A;rewrite Final,Same;[apply Old;exact A|lia|];intros c In Eq;subst a;pose proof(offset_small c);
rewrite frame_slot_offset in A by(pose proof(w2n_lt next);lia);lia.
Qed.
End Qz147d.

Module Qz147e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qz147d Qz147c Qz147b Qze96 Qzc06 Qze97 Qzc08 Qz16b Qz189 Qz542.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition row_component row c:=let a:=table_arrays_at row in match c with
|key_array=>array_keys a|node_array=>array_nodes a|order_array=>array_order a end.

Theorem reusable_copy_inputs {F}(s:state 64 F)hp row:
mapped s ->reusable_instance_ready s hp row ->
let tab:=table_address row in let lanes:=table_lanes row in let cap:=array_capacity(table_arrays_at row)in
aligned 3 tab /\w2n tab+88<=w2n hp /\leaf_table_slot s tab 80(n2w cap) /\leaf_table_slot s tab 8(n2w(8*lanes)) /\
forall c,component_before s tab hp cap lanes c(row_component row c).
Proof.
intros M (_ & Width & Wide & Half & Ak & An & Ao & End & pos & next & live & slots & Layout & Header & _) tab lanes cap.
fold cap in End,Layout,Header;unfold insertion_table_layout in Layout.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pos & Sz & [D _] & S & K & Nn & P & O).
assert(At:aligned 3 tab).
{ apply mapped_word_aligned;rewrite <-(proj2 M);change(memaddrs s(tab+n2w 0)%w)in D;rewrite(proj1 WORD_ADD_0)in D;exact D. }
split;[exact At|split;[unfold tab;lia|split;[apply Header;right;right;left;reflexivity|split;[exact S|]]]].
intros c;destruct c;unfold component_before;cbn[row_component component_offset component_count component_lanes];
split;[exact K|split;[exact Ak|]|exact Nn|split;[exact An|]|exact O|split;[exact Ao|]];
unfold table_stride in Kn;unfold lanes,component_count;cbn[component_lanes];nia.
Qed.
Theorem reusable_copy_images {F}(s t:state 64 F)hp row ret:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let cap:=array_capacity(table_arrays_at row)in let lanes:=table_lanes row in
ret=ValWord hp /\array_images s t hp(heap_next hp(n2w 88))cap lanes(row_component row)cache_components /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(table_address row+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ready H Al L T Run cap lanes.
destruct(reusable_copy_inputs s hp row M Ready)as(At & Low & Cap & Str & Src).
exact(returned_cache_images s t (table_address row)hp cap lanes(row_component row)ret M H Al At L Low T Cap Str Src Run).
Qed.
End Qz147e.

Module Qz147f.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import SourceSemantics Parameters.
Import Qz581 Qz562 Qz569 Qz637 Qz535 Qz53c Qz57e Qz2f5 Qz4a Qz51 Qz153 Qz150 Qz14e Qz549 Qz57d.
Open Scope N_scope.
Lemma image_order_slots {F}(s t:state 64 F) old new cap:
copied_words s t old new(cap+1) ->forall i,w2n i<=cap ->memory t(order_slot new i)=memory s(order_slot old i).
Proof. intros Copy i Ix;rewrite !order_slot_offset;apply Copy;lia. Qed.
Lemma image_node_cells {F}(s t:state 64 F) old new cap:
mapped t ->sourceBase<=w2n new ->w2n new+(cap+1)*32<=scratchStart ->aligned 3 new ->
copied_words s t old new((cap+1)*4) ->forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->
memory t(node_field_word new i(n2w off))=memory s(node_field_word old i(n2w off)) /\memaddrs t(node_field_word new i(n2w off)).
Proof.
intros M B E Al Copy i off Ix In;assert(Lane:exists j,off=8*j /\j<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(j & -> & J);rewrite !array_field_address;split;[apply Copy;lia|].
rewrite(proj2 M);apply heap_word_access;assert(Small:scratchStart<dimword 64)by reflexivity;
try(rewrite frame_slot_offset by lia;lia);apply aligned_offset;[exact Al|lia|lia].
Qed.
Theorem image_key_bits {F}(s t:state 64 F) old new cap lanes size:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 new ->
sourceBase<=w2n old ->w2n old+(cap+1)*(8*lanes)<=scratchStart ->
sourceBase<=w2n new ->w2n new+(cap+1)*(8*lanes)<=scratchStart ->size<=8*lanes ->
copied_words s t old new((cap+1)*lanes) ->forall i q,w2n i<=cap ->w2n q<size*8 ->
key_bit t(slot_address new i(8*lanes))q=key_bit s(slot_address old i(8*lanes))q.
Proof.
intros M Mt End Ao An Bo Eo Bn En Width Copy i q Ix Cut.
assert(Cells:forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot new idx)=memory s(order_slot old idx)).
{ intros;rewrite !order_slot_offset;apply Copy;assumption. }
pose proof(relocated_word_bytes s t old new ((cap+1)*lanes) M Mt End Ao An Bo ltac:(nia) Bn ltac:(nia) Cells)as Bytes.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
pose proof(N.mul_le_mono_r _ _ (8*lanes) Ix)as Off.
unfold key_bit;fold j;unfold slot_address.
change(byte_offset new(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset new(w2n i*(8*lanes)))j).
change(byte_offset old(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset old(w2n i*(8*lanes)))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End Qz147f.
