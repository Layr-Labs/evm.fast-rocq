From Candidate Require Import ProofBatch0064 ProofBatch0052 ProofBatch0051 ProofBatch0046 ProofBatch0021 ProofBatch0023 ProofBatch0000 ProofBatch0002 ProofBatch0011 ProofBatch0032 ProofBatch0033 ProofBatch0039 ProofBatch0038 ProofBatch0047 ProofBatch0003 ProofBatch0012 ProofBatch0013 ProofBatch0001 ProofBatch0024 ProofBatch0004 ProofBatch0056 ProofBatch0018 ProofBatch0037 ProofBatch0022 ProofBatch0036 ProofBatch0014 ProofBatch0054 ProofBatch0026 ProofBatch0020 ProofBatch0053 ProofBatch0040 ProofBatch0006 ProofBatch0045 ProofBatch0029 ProofBatch0044 ProofBatch0010 ProofBatch0048 ProofBatch0035 ProofBatch0005 ProofBatch0055 ProofBatch0049 ProofBatch0061 ProofBatch0057 ProofBatch0058 ProofBatch0059 ProofBatch0063 ProofBatch0025 ProofBatch0042 ProofBatch0034 ProofBatch0030 ProofBatch0050 ProofBatch0043 ProofBatch0028 ProofBatch0008 ProofBatch0007 ProofBatch0027 ProofBatch0031 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.

Module Qz1300.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12ff Qzcaa Qzc31 Qz9ae Qz2a0 Qzca9 Qz9ed Qz9e5 Qz2f5 Qz2f4 Qz9cc Qz17 Qz5f Qz162 Qz4b Qz40a Qz400 Qz436 Qz5 Qz3 Qz1 Qz9fd Qz67b Qzc62.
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
End Qz1300.

Module Qz1301.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1300 Qz12ff Qz12f9 Qz12f8 Qz5ea Qz5eb Qzcaa Qzccd Qzcab Qzc31 Qz2a0 Qz9e4 Qz9ed Qza00 Qz99a Qz2f4 Qzc99 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz40a Qz60f Qz31c Qzc76 Qz9fd Qz8c Qz1a2 Qza01 Qz9b4 Qzc62.
Import Qz12fe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example validation_digit_observer:
digit_observer_checked(before_call "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:before_call "validate_header" validation_site=true.
Proof. vm_compute;reflexivity. Qed.

Import Qzea6.

Theorem initialized_environment_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists out hp ws bs item,reached Qz1d.entry_call start environment_setup out /\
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
assert(At:reached Qz1d.entry_call start header_body en).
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
End Qz1301.

Module Qz1302.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1301 Qz12ff Qz12f9 Qzc31 Qz9ae Qz2a0 Qzc86 Qzccf Qzc83 Qz248 Qz511 Qz2c8 Qz4be Qz4bf Qz516 Qz1c7 Qza01 Qz9e5 Qz2f5 Qz2f4 Qz9e4 Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz40a Qz60f Qz31c Qzc76 Qz9fd Qz8c Qz1a2 Qzdf8 Qz9ed Qz356 Qz357 Qz94 Qzc62.
Import Qz12fe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init (before_mark(before_call "execute_block")environment_setup)=true.
Proof. vm_compute;reflexivity. Qed.

Import Qzea6.

Theorem initialized_execute_suffix_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists t hp ws bs item,reached Qz1d.entry_call start execute_suffix t /\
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
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists en hp ws bs item,reached Qz1d.entry_call start block_body en /\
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
inversion Call;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys
(child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz1302.

Module Qz1303.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1302 Qz12ff Qz12f9 Qzc31 Qz9ae Qz1c7 Qz29d Qzcd5 Qzcd2 Qzd49 Qzcd3 Qzd48 Qzccf Qz62f Qz60f Qz31c Qz40a Qza01 Qz2f5 Qz2f4 Qz9e4 Qz4bf Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9fd Qz1a2 Qzdf8 Qz9ed Qzc62.
Import Qz12fe.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_body=true.
Proof. vm_compute;reflexivity. Qed.

Import Qzea6.

Theorem initialized_builder_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1d.entry_call start bal_initialization_site b /\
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
End Qz1303.

Module Qz1304.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1303 Qz12ff Qz12f9 Qzc31 Qz9ae Qzce4 Qzce6 Qzcdb Qzcd3 Qzcd2 Qzd4b Qzcda Qzd48 Qz60f Qz31c Qz40a Qza01 Qz2f5 Qz2f4 Qz9e4 Qz4bf Qz17 Qz1d Qz7e Qz19d Qz5 Qz3 Qz431 Qz2ff Qz1a3 Qz22 Qz437 Qz162 Qz5f Qz4b Qz9fd Qz1a2 Qzdf8 Qzc62 Qzc61.
Import Qz12fe.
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

Import Qzea6.

Theorem initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1d.entry_call start beacon_call_site b /\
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
End Qz1304.

Module Qz1305.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qzefa Qzefd Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1156.
Import Qze58.
Import Qz6b5 Qzd64 Qzc30 Qz9b5 Qz6b1 Qz1159 Qz1158 Qzc2f Qz9fa.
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
End Qz1305.

Module Qz1306.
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
Import Qz162 Qz5 Qz19d Qz7e Qz1d Qz3 Qz4b Qz63 Qz436 Qzea6 Qz1158 Qz5f2 Qz60f Qz6b5 Qzc30 Qz183 Qzcdb Qz2a0 Qz9fd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qz12e3 Qz1304 Qzd5d Qz12fe Qzc62 Qz112e Qz1305 Qz9ec Qzc2f Qz6b0 Qz6af Qz97e Qzcd2 Qzc31 Qz5f Qzb34 Qz1a2 Qz437 Qzd46.
Import Qz12ec Qzdb.
Theorem initialized_ordered_replay_block input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b hp ws lo hi bs storage,reached Qz1d.entry_call start beacon_call_site b /\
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
End Qz1306.

Module Qz1307.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import Qz100e Qz3 Qz7e Qz100d Qz1232 Qz12d8.
Local Opaque evaluate.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Lemma fixed_binding_tail {F} k sh f args tail (en u caller:state 64 F) target:
lchild(DecCall k sh f args tail)en tail u ->
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->
lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq & _)|(q & v & Step & Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct H as(? & ? & ? & ?) end.
match goal with R:lreach ?p ?x ?t ?c |- lreach ?p ?y ?t ?c =>replace y with x by congruence;exact R end.
Qed.
Theorem replay_suffix_at {F}(en copied gate site:state 64 F)p:
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
p<>replay ->p<>after_cache_copy ->lreach replay en p site ->lreach after_root_table gate p site.
Proof.
intros Copy New D1 D2 At.
apply(fixed_binding_tail _ _ _ _ _ copied gate site p New D2).
exact(fixed_binding_tail _ _ _ _ _ en copied site p Copy D1 At).
Qed.
Import Qz1247.
Local Lemma child_length {F} p(s:state 64 F)q u:lchild p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof.
destruct 1;cbn[subs List.length]; try rewrite List.length_app;try lia.
destruct(negb _);lia.
Qed.
Local Lemma reach_length {F} p(s:state 64 F)q u:lreach p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof. induction 1;[lia|eapply Nat.le_trans;[eapply child_length;eassumption|assumption]]. Qed.
Local Lemma replay_prefix_root {F} p(s t:state 64 F):
(p=after_cache_copy \/p=after_root_table) ->lreach p s p t ->s=t.
Proof.
intros Is At;destruct(lreach_first _ _ _ _ At)as[(_ & Eq)|(q & u & Edge & Tail)];[congruence|].
pose proof(reach_length _ _ _ _ Tail)as Le.
assert(Lt:(List.length(subs q)<List.length(subs p))%nat)by(destruct Is as[->| ->];inversion Edge;subst;apply Nat.lt_succ_diag_r);lia.
Qed.
Theorem replay_prefix_edges {F}(en copied gate:state 64 F):
lreach replay en after_cache_copy copied ->lreach after_cache_copy copied after_root_table gate ->
lchild replay en after_cache_copy copied /\lchild after_cache_copy copied after_root_table gate.
Proof.
intros First Second;split.
- destruct(lreach_first _ _ _ _ First)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(E:q=after_cache_copy)by(inversion Edge;reflexivity);subst q.
rewrite <-(replay_prefix_root _ u copied(or_introl eq_refl)Tail);exact Edge.
- destruct(lreach_first _ _ _ _ Second)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(E:q=after_root_table)by(inversion Edge;reflexivity);subst q.
rewrite <-(replay_prefix_root _ u gate(or_intror eq_refl)Tail);exact Edge.
Qed.
End Qz1307.

Module Qz1308.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import extra.
Import Qz1017 Qz46 Qz12f0 Qz1a2 Qz1231 Qzd78 Qz9f7 Qze15 Qz2f9 Qz7f Qz100e Qzdb Qz1239 Qz12d8 Qz2a5 ProtectedGlobal Qz2f5 Qz93e Qz101c Qz337 Qz29f Qz6ae Qz101b Qz797.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition sw_tail:=match after_root_table with Dec _ _ _ p=>p|_=>Skip end.
Local Example read_checks:call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(function_body guestFn_htab_copy)=true /\
call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(function_body guestFn_htab_new)=true /\
keeps_local(strlit "sw")sw_tail &&nobind(strlit "sw")sw_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem replay_item_storage_pointer {F}(en caller:state 64 F)cache row bs tab p:
mapped en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->
w2n bs+40<=w2n cache ->leaf_table_slot en bs 32 tab ->
(p=account_cache_item \/p=storage_cache_item) ->lreach replay en p caller ->has_word caller(strlit "sw")tab.
Proof.
intros M H Al L Row Bs [Dom Slot] Fit [D32 V32] Item Visit.
assert(Diff:p<>replay /\p<>after_cache_copy /\p<>after_root_table)by(destruct Item as[->| ->];repeat split;discriminate).
destruct Diff as(D1 & D2 & D3).
assert(Arg:eval en(gas_load(strlit "bs")72)=Some(ValWord(table_address row))).
{ unfold gas_load;cbn[eval];rewrite(gas_address_eval _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold gas_cell in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(ProofBatch0063.Qz1232.binding_path _ _ _ _ after_cache_copy en caller p D1 Visit)as(body & ls & rt & val & z & (vs & Args & Lookup & _) & Run & Step & Tail).
change(OPT_MMAP(eval en)[gas_load(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ ProofBatch0063.Qz1232.copy_decl Lookup)as(q & [= <-] & T & ->).
set(entry:=set_locals ls(dec_clock en))in *.
destruct(returned_cache_ownership false entry z cache row val M (ready_same_memory en entry cache row Row eq_refl eq_refl eq_refl) H Al L T Run Logic.I)
as(keys & nodes & ord & stop & -> & Hz & Az & Limit & Rc & J & Old).
set(copied:=set_var(strlit "cache")(ValWord cache)(set_locals(locals en)z))in *.
assert(Mc:mapped copied)by exact(mapped_preserved _ _ _ _ Run M).
pose proof(full_globals_sound (strlit "bs") _ (preserves_key_sound _ 6) _ (proj1 read_checks) entry z _ (proj1 M)Run)as Bs1.
destruct(ProofBatch0063.Qz1232.binding_path _ _ _ _ after_root_table copied caller p D2 Tail)as(body & ls2 & rt2 & v & last & Enter & Body & Step2 & Rest).
pose proof Enter as(vs & _ & Lookup2 & _);rewrite(proj1 Mc)in Lookup2.
destruct(returning_replay_allocation copied last (strlit "htab_new")vs body ls2 rt2 _ v eq_refl Mc Hz Limit Lookup2 Body)as(_ & Older).
pose proof(mapped_body copied _ vs _ _ _ body ls2 rt2 (proj1 Mc)ProofBatch0064.Qz12d8.new_decl ltac:(rewrite(proj1 Mc);exact Lookup2))as ->.
set(gate:=set_var(strlit "new_roots")v(set_locals(locals copied)last))in *.
pose proof(full_globals_sound(strlit "bs") _ (preserves_key_sound _ 6) _ (proj1(proj2 read_checks)) (set_locals ls2(dec_clock copied))last _ (proj1 Mc) Body)as Bs2.
assert(Global:FLOOKUP(globals gate)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs));rewrite Bs2;change(FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs));rewrite Bs1;exact Bs).
assert(Top:w2n cache<=w2n stop).
{ pose proof(replay_segment_interval z stop (copied_cache_row row cache keys nodes ord) cache 88 cache Rc
(or_introl(conj eq_refl eq_refl))ltac:(unfold contained_word;lia))as(_ & Bound);lia. }
assert(Adr:w2n(bs+n2w 32)%w=w2n bs+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt cache);lia);reflexivity).
assert(Cell:memory gate(bs+n2w 32)%w=panSem.Word tab).
{ change(memory last(bs+n2w 32)%w=panSem.Word tab);rewrite Older by lia;change(memory z(bs+n2w 32)%w=panSem.Word tab);rewrite Old by lia;exact V32. }
change(lreach(Dec(strlit "sw")One(gas_load(strlit "bs")32)sw_tail)gate p caller)in Rest.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq & _)|(value & Read & Path)];[contradiction D3|].
destruct(load_scalar_word _ _ _ _ (gas_address_eval _ _ _ _ Global) Read)as(w & -> & Word).
rewrite Cell in Word;injection Word as <-.
unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2(proj2 read_checks))Path);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1308.

Module Qz1309.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1308 Qz797 Qzd78 Qz9f7 Qz1c8 Qz12f0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem replay_item_from_interval {F}(en site:state 64 F)cache upper bs row storage hi p:
mapped en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
reusable_instance_ready en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->hi<=w2n(table_address storage) ->
(p=account_cache_item \/p=storage_cache_item) ->lreach replay en p site ->replay_registry_interval en upper hi site ->
has_word site(strlit "sw")(table_address storage) /\reusable_instance_ready site cache storage.
Proof.
intros M H Al L Row Bs Slot Fit Sw Upper Ready Floor It At (_ & Frame).
split;[exact(replay_item_storage_pointer en site cache row bs _ p M H Al L Row Bs Slot Fit Sw It At)|].
pose proof Ready as(Base & Key & Wide & Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
pose proof(lreach_reached _ _ _ _ At)as Reach.
apply(reusable_contents_frame en site upper cache _ _ _ (table_lanes storage) _ Content Upper Key eq_refl
(reached_domain _ _ _ _ Reach)(Qz797.reached_byte_order _ _ _ _ Reach)).
intros b n w Seg C;destruct(replay_segment_interval en upper storage b n w Ready Seg C)as(Lo & Top).
exact(Frame w ltac:(lia) Top).
Qed.
End Qz1309.

Module Qz130a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz100d Qz7e Qz465 Qz6f Qz50 Qz3c Qz1b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1290.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis monotone:forall s t,state_frame t=state_frame s ->clock t<=clock s ->P s ->P t.
Local Abbreviation normal_region_phrase := (Qz1290.normal_region_phrase root en P).

Hypothesis atomic:forall p,leaf p=true ->normal_region_phrase p.
Hypothesis binding:forall key sh f args tail (s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma bounded_region_while g b:ordinary_with_bytes b=true ->normal_region_phrase b ->normal_region_phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(byte_flow_sound b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(monotone s (dec_clock s) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia) Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem bounded_region_sound p:normal_region_check leaf bound p=true ->normal_region_phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _ (Dec _ ?sh _ _) _=>assert(Shape:sh=shape_of v) end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(monotone u (leave_local st u _) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia)(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(monotone st (set_var _ v st) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia) Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(seq_done _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _ (lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _ (lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply bounded_region_while;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(monotone v (leave_local st v _) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia)(IHp B _ _ (lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem bounded_region_at_site q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(monotone s (set_var x val s) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia) Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(bounded_region_sound p (proj1 Safe) s u(lrs _ _ _ _ _ _ At(l_seql p q s)) Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia) Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(bounded_region_sound p Body (dec_clock s) u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia) Own)H2).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qz130a.

Module Qz130b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz2a0 Qz50 Qz63.
Import Qz1290 Qz31f Qz7e Qz19d Qz100d Qzca Qzfb8 Qz6d3 Qz60 Qz100e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12d6 Qz130a Qz31c.
Lemma monotone_returning_calls {F} root(en:state 64 F)(P:state 64 F->Prop) family:
normal_region_check(normal_call_leaf family)family root=true ->
(forall s t,state_frame t=state_frame s ->clock t<=clock s ->P s ->P t) ->
(forall p f args,family f=true ->calls_here p f args ->returning_site_frame root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,normal_call_leaf family p=true ->normal_region_phrase root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[normal_call_leaf]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);eapply (Same u);[reflexivity|apply N.le_refl|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
eapply (Same z);[reflexivity|apply N.le_refl|];eapply(Calls (Call(Some(Some(Local,key),None))m l) m l Mark (conj eq_refl eq_refl) u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(assigned_call_clock _ _ _ _ _ Run)))|exact Body].
+ destruct(call_none _ _ _ _ Run)as(body & ls & rt & val & z & Enter & Body & ->).
eapply (Same z);[reflexivity|apply N.le_refl|];exact(Calls (Call(Some(None,None))m l) m l Mark(conj eq_refl eq_refl) u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail (st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|apply N.le_refl|]end;eapply(Calls (DecCall key (shape_of val) f args tail) f args Name(conj eq_refl eq_refl));eassumption. }
destruct(bounded_region_at_site root en P (normal_call_leaf family)family Same Atom Bind q s Check Initial Site)as[(_ & Done)|(p & u & Leaf & At & Own & Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(? & ? & Edge & _)];[exact Own|].
inversion Edge;subst;cbn[normal_call_leaf]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.

(** A returning call can use the invariant at earlier program points, including
    the allocation that supplied its arguments. The induction index orders the
    proof only. The reflected cost of a Pancake step is unchanged. *)
Theorem returning_calls_with_history {F} root(en:state 64 F)(P:state 64 F->Prop) family:
normal_region_check(normal_call_leaf family)family root=true ->
(forall s t,state_frame t=state_frame s ->P s ->P t) ->
(forall p f args,family f=true ->calls_here p f args ->forall s pc ls rt ret t,
lreach root en p s ->P s ->Qz7e.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Frame Calls Init.
assert(Sweep:forall used q s,lreach root en q s ->clock en-clock s<=used ->P s).
{ induction used as[used IH]using(well_founded_induction N.lt_wf_0).
intros q s Route Bound.
set(Cut:=fun t:state 64 F=>clock en-clock t<=used ->P t).
enough (C:Cut s)by(exact(C Bound)).
eapply(monotone_returning_calls root en Cut family Check).
- intros x y Same Decl Own Limit;apply(Frame x y Same);apply Own;lia.
- intros p f args Family Here x pc ls rt ret t At Own Enter Run Limit.
pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le.
apply(Calls p f args Family Here x pc ls rt ret t At ltac:(apply Own;lia) Enter Run).
intros target prior Visit Strict;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Visit))as Top.
eapply(IH (clock en-clock prior));[lia|exact Visit|lia].
- exact(fun _=>Init).
- exact Route. }
intros q s At;exact(Sweep _ q s At(N.le_refl _)).
Qed.
End Qz130b.

Module Qz130c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12ed.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Local Example pair_sites_checked:
normal_region_check(normal_call_leaf replay_call_family)replay_call_family after_root_table=true /\
List.filter replay_setter_site(subs after_root_table)=[storage_cache_site;storage_root_write;account_table_site].
Proof. vm_compute;split;reflexivity. Qed.
Definition remaining_pair_writer f:=replay_call_family f &&negb(replay_readers f||replay_allocators f||bool_decide(f=strlit "htab_set")).
Import Qz130b.
Definition history_site_frame {F} root (en:state 64 F)(P:state 64 F->Prop)p f args:=
forall s pc ls rt ret t,lreach root en p s ->P s ->Qz7e.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t.
Theorem replay_pair_history {F}(start en copied u:state 64 F)cache roots protect:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en after_cache_copy copied ->lreach after_cache_copy copied after_root_table u ->
has_word copied(strlit "cache")cache ->has_word u(strlit "new_roots")roots ->w2n cache<=w2n roots ->
replay_table_pair cache roots protect u ->replay_item_inputs en cache ->
(forall p f args,remaining_pair_writer f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots protect)p f args) ->
forall q caller,lreach after_root_table u q caller ->replay_table_pair cache roots protect caller.
Proof.
intros M B Outer Copy Root Cache Roots Order Init Items Writers.
apply(returning_calls_with_history after_root_table u _ replay_call_family(proj1 pair_sites_checked));[exact(replay_pair_frame _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Body History.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Root At)as Tail.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Copy Tail)as Route.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Route))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
pose proof(path_mapped _ _ _ _ M Outer)as Me.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
apply(replay_pair_frame _ _ _ s t);[exact(ProofBatch0063.Qz123a.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Body)|exact Own]. }
destruct(replay_allocators f)eqn:Alloc;[exact(replay_pair_alloc s t cache roots protect f args pc ls rt ret Ms Alloc Own Enter Body)|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Test.
2:{ assert(W:remaining_pair_writer f=true)by(unfold remaining_pair_writer;rewrite Family,Read,Alloc,Test;reflexivity).
exact(Writers p f args W Here s pc ls rt ret t At Own Enter Body History). }
apply bool_decide_spec in Test;subst f.
assert(In:List.In p(List.filter replay_setter_site(subs after_root_table))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[E _];subst;reflexivity. }
rewrite(proj2 pair_sites_checked)in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_ <-].
- eapply proj1;eapply(replay_pair_set_call start s t cache roots protect (strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(replay_cache_local copied s cache _ Cache Tail) Own);[|exact Enter|exact Body].
intros key V;exact(storage_replay_item_key false en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site)).
- apply replay_pair_swap;eapply proj1;eapply(replay_pair_set_call start s t roots cache protect (strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual
(or_intror eq_refl)(root_table_local u s roots _ Roots At)(replay_pair_swap _ _ _ _ Own));[|exact Enter|exact Body].
intros key V;pose proof(storage_replay_item_key true en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia.
- eapply proj1;eapply(replay_pair_set_call start s t cache roots protect (strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(replay_cache_local copied s cache _ Cache Tail) Own);[|exact Enter|exact Body].
intros key V;exact(account_cache_item_key en s cache key Me Route V(fun x Site=>Items _ x(or_introl eq_refl)Site)).
Qed.
End Qz130c.

Module Qz130d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz130c Qz12ed Qz12f0 Qz1233 Qz944 Qz945.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Example replay_setter_sites:List.filter replay_setter_site(subs replay)=[storage_cache_site;storage_root_write;account_table_site].
Proof. vm_compute;reflexivity. Qed.
Definition replay_pair_at_setters {F}(en:state 64 F)cache:Prop:=
forall p caller args,lreach replay en p caller ->calls_here p(strlit "htab_set")args ->
exists roots,has_word caller(strlit "cache")cache /\has_word caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\replay_table_pair cache roots(old_cache_words cache)caller.
Local Lemma registry_after_table {F}(en caller last:state 64 F)ws hi cache roots:
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->replay_registry_interval en ws hi caller ->
replay_table_pair cache roots(old_cache_words cache)last ->
(forall a,old_cache_words cache a ->memory last a=memory caller a) ->
replay_registry_interval en ws hi last.
Proof.
intros Low Enough Old(_ & Saved)(hp & r & b & Ptr & Lim & A & _ & _ & _ & R & _) Writes.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A;lia. }
split;[exists hp;split;[exact Ptr|split;lia]|].
intros a L U;rewrite Writes;[exact(Saved a L U)|].
exists(n2w 88),(w2n cache-88);change(w2n(n2w 88:word 64))with 88;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Import Qz45b.
Theorem replay_set_registry_step {F}(start en caller t:state 64 F)cache ws hi roots p args pc ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
(forall q x,(q=account_cache_item \/ q=storage_cache_item) ->lreach replay en q x ->clock caller<=clock x ->
exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
has_word caller(strlit "cache")cache ->has_word caller(strlit "new_roots")roots ->
w2n cache+88<=w2n roots ->replay_table_pair cache roots(old_cache_words cache)caller ->
calls_here p(strlit "htab_set")args ->lreach replay en p caller ->replay_registry_interval en ws hi caller ->
Qz7e.entry_call caller(strlit "htab_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(r,t) ->finish_or_error r ->replay_table_pair cache roots(old_cache_words cache)t /\replay_registry_interval en ws hi t.
Proof.
intros M B Scope Low Enough Older Items Cache Roots Order Pair Here At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Scope)as Me.
pose proof(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ At))as Actual.
destruct(quiet_call_finishes_as_return caller t (strlit "htab_set") args pc ls rt r (path_code _ _ (proj1 M) _ _ Actual)
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(In:List.In p(List.filter replay_setter_site(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
rewrite replay_setter_sites in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_ <-].
- destruct(replay_pair_set_call start caller t cache roots (old_cache_words cache)(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret
M B Actual (or_introl eq_refl)Cache Pair
(fun key V=>storage_replay_item_key_history false en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site))Enter Run)as(New & Words).
exact(conj New(registry_after_table en caller t ws hi cache roots Low Enough Older Prior New Words)).
- destruct(replay_pair_set_call start caller t roots cache (old_cache_words cache)(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret
M B Actual (or_intror eq_refl)Roots (replay_pair_swap _ _ _ _ Pair)
ltac:(intros key V;pose proof(storage_replay_item_key_history true en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia)Enter Run)as(New & Words).
pose proof(replay_pair_swap _ _ _ _ New)as PairT;exact(conj PairT(registry_after_table en caller t ws hi cache roots Low Enough Older Prior PairT Words)).
- destruct(replay_pair_set_call start caller t cache roots (old_cache_words cache)(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret
M B Actual (or_introl eq_refl)Cache Pair
(fun key V=>account_cache_item_key_history en caller cache key Me At V(fun x Site=>Items _ x(or_introl eq_refl)Site))Enter Run)as(New & Words).
exact(conj New(registry_after_table en caller t ws hi cache roots Low Enough Older Prior New Words)).
Qed.

Theorem replay_set_registry {F}(start en:state 64 F)cache ws hi:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
replay_item_inputs en cache ->replay_pair_at_setters en cache ->
forall p args,calls_here p(strlit "htab_set")args ->
preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p(strlit "htab_set")args.
Proof.
intros M B Scope Low Enough Older Items Tables p args Here caller pc ls rt r t At Prior Enter Run Flow.
destruct(Tables p caller args At Here)as(roots & Cache & Roots & Order & Pair).
exact(proj2(replay_set_registry_step start en caller t cache ws hi roots p args pc ls rt r M B Scope Low Enough Older
(fun q x It Reach _=>Items q x It Reach) Cache Roots Order Pair Here At Prior Enter Run Flow)).
Qed.
End Qz130d.

Module Qz130e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1307 Qz1309 Qz130d Qz130c Qz130b Qz100e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_tables_and_source {F}(en:state 64 F)cache roots upper hi(s:state 64 F):=
replay_table_pair cache roots(old_cache_words cache)s /\replay_registry_interval en upper hi s.
Theorem replay_table_step_from_history {F}(start en copied gate:state 64 F)cache roots upper bs row storage hi p args:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
88<=hi ->112<=w2n cache ->hi<=w2n(table_address storage) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->
calls_here p(strlit "htab_set")args ->
history_site_frame after_root_table gate(replay_tables_and_source en cache roots upper hi)p(strlit "htab_set")args.
Proof.
intros M B Scope H Al Lim Row Bs Slot Fit Sw Upper Ready Width Hi Enough Floor Copy New Cache Roots Order Here
s pc ls rt ret t At (Pair & Interval) Enter Run History.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Second At)as Tail.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ First Tail)as All.
assert(Decl:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Lt;destruct Enter as(vs & _ & _ & Tick);cbn[set_locals dec_clock clock set_clock]in Lt;lia. }
refine(replay_set_registry_step start en s t cache upper hi roots p args pc ls rt (Some(panSem.Return ret)) M B Scope Hi Enough Upper
_ (replay_cache_local copied s cache p Cache Tail)(root_table_local gate s roots p Roots At) Order Pair Here All Interval Enter Run Logic.I).
intros q x Item Reach Old.
assert(Suffix:lreach after_root_table gate q x).
{ apply(replay_suffix_at en copied gate x q Copy New);[destruct Item as[->| ->];discriminate|destruct Item as[->| ->];discriminate|exact Reach]. }
pose proof(proj2(History q x Suffix ltac:(lia)))as Words.
destruct(replay_item_from_interval en x cache upper bs row storage hi q (path_mapped _ _ _ _ M Scope) H Al Lim Row Bs Slot Fit Sw Upper Ready Floor Item Reach Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
Qed.
End Qz130e.

Module Qz130f.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1256 Qz1250 Qz3 Qz1 Qz1247 Qz891 Qz45b Qz12c8 Qz17 Qz4d1 Qz944 Qz2ff Qz945 Qz19d Qz31f Qz7e Qz40a Qzea6 Qz12cd Qz12db Qz1235 Qz1a3 Qz5 Qz100d Qz1d Qz4b.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Definition account_output_call p:=
if invokes_name(strlit "encode_account")p
then replay_account_encoding(strlit "enc")p || replay_account_encoding(strlit "enc2")p
else true.

Local Example replay_account_calls_checked:
forallb account_output_call(Qz1247.subs replay_body)=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma account_output_operand p key args:
replay_account_encoding key p=true ->calls_here p(strlit "encode_account")args ->
List.nth_error args 4=Some(Var Local key).
Proof.
destruct p;cbn[replay_account_encoding];try discriminate.
lazymatch goal with |-context[match ?ops with _=>_ end] =>
destruct ops as[|a[|b[|c[|d[|out[|extra more]]]]]] end;try discriminate.
destruct out;try discriminate;destruct v;try discriminate.
intros Check Here;cbn[calls_here]in Here;destruct Here as(_ & <-).
apply andb_true_iff in Check as(_ & Name);apply bool_decide_spec in Name;subst;reflexivity.
all:destruct out;intro Impossible;cbn in Impossible;try discriminate Impossible.
all:match goal with kind:varkind |- _=>destruct kind;discriminate Impossible end.
Qed.

Local Example account_encoder_decl:
FLOOKUP guest_table(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],
(function_body guestFn_encode_account,One)) /\evm_quiet_fn(strlit "encode_account")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_account_encoding_interval {F}(start en s t:state 64 F) ws lo hi upper p args body ls rt r:
mapped start ->reached Qz1d.entry_call start replay_body en ->
registered_witness_layout start en ws lo hi ->hi<=w2n upper ->
allocated_through(w2n upper)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "encode_account")args ->
Qz7e.entry_call s(strlit "encode_account")args body ls rt ->
replay_registry_interval en upper hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
replay_registry_interval en upper hi t.
Proof.
intros Map Scope Layout Hi Alloc At Here Enter (Heap & Keep) Run Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Scope)as EntryCode.
pose proof(lreach_reached _ _ _ _ At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Scope Reach)as Actual.
pose proof(path_code _ _ (proj1 Map) _ _ Actual)as Code.
pose proof(account_encoder_installed_scratch start s p args Map Actual Here)as HashBinding.
destruct(quiet_call_finishes_as_return s t(strlit "encode_account")args body ls rt r
Code(proj2 account_encoder_decl)Enter Run Flow)as(ret & ->).
assert(Mark:invokes_name(strlit "encode_account")p=true).
{ unfold invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(proj1(forallb_forall _ _)replay_account_calls_checked p(Qz1247.lreach_sub _ _ _ _ At))as SiteCheck.
unfold account_output_call in SiteCheck;rewrite Mark in SiteCheck.
assert(Site:exists key,(key=strlit "enc" \/ key=strlit "enc2") /\replay_account_encoding key p=true).
{ apply orb_true_iff in SiteCheck as[First|Second];[exists(strlit "enc")|exists(strlit "enc2")];auto. }
destruct Site as(key & Key & Match).
destruct(replay_account_buffer en s(w2n upper)p key EntryCode Alloc At Key Match)as(out & Out & Low & Extent).
destruct(checked_scalar_call_argument s(strlit "encode_account")args body ls rt _ _ _
4%nat(strlit "out")(Var Local key)Code Enter(proj1 account_encoder_decl)eq_refl
(account_output_operand p key args Match Here))as(destination & -> & Eval & Bound).
change(eval s(Var Local key)=Some(ValWord out))in Out.
rewrite Out in Eval;injection Eval as <-.
destruct Layout as(_ & _ & _ & _ & HashRoom & _).
assert(Scratch:forall scratch,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch) ->
w2n scratch+32<=hi).
{ intros scratch Pointer;rewrite HashBinding in Pointer;pose proof(HashRoom scratch Pointer);lia. }
assert(Width:w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity).
destruct(returning_account_encoder_frame (set_locals ls(dec_clock s))t out ret Code Bound ltac:(lia)
(fun scratch Pointer=>ltac:(pose proof(Scratch scratch Pointer);lia))Run)
as(scratch & Pointer & Globals & Words).
pose proof(Scratch scratch Pointer)as Below.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Words by(first[left;lia|right;lia]);exact(Keep a L U).
Qed.
End Qz130f.

Module Qz1310.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12f0 Qz126d Qz126c Qz130f Qz1256 Qzea6 Qz891 Qz436 Qz890 Qz12cd.
Local Example parents:forallb enc_parent(subs after_root_table)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma allocated_encoder_origin {F}(en caller:state 64 F)site xs:
lreach after_root_table en site caller ->calls_here site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach after_root_table en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s /\
Qz7e.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:enc_args site=Some xs)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:enc_args after_root_table=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _) parents p (lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[enc_parent]in Check;unfold clear_enc in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply alloc128_spec in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply dst_key_spec.
Qed.

Theorem pair_account_encoding {F}(start en u caller t:state 64 F)cache roots protect ws lo hi p args pc ls rt ret:
mapped start ->reached Qz1d.entry_call start(function_body guestFn_compute_state_root)en ->
registered_witness_layout start en ws lo hi ->hi<=w2n cache ->w2n cache<=w2n roots ->
lreach (function_body guestFn_compute_state_root)en after_root_table u ->
lreach after_root_table u p caller ->calls_here p(strlit "encode_account")args ->
Qz7e.entry_call caller(strlit "encode_account")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
replay_table_pair cache roots protect t.
Proof.
intros M Scope Layout Early Order Begin At Here Enter Run History.
pose proof(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin At)))as Actual.
pose proof(account_encoder_installed_scratch start caller p args M Actual Here)as Hash.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C.
destruct(allocated_encoder_origin u caller p args At Here)
as(s & key & a & als & art & val & mid & Parent & Alloc & Returns & -> & Operand).
pose proof(path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Parent))))as Cs.
pose proof Alloc as(_ & _ & _ & Time).
assert(Lt:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0063.Qz126c.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s)) mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
set(bound:=set_var key (ValWord hp)(set_locals(locals s)mid))in *.
destruct(checked_scalar_call_argument bound _ args pc ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0063.Qz126c.account_decl eq_refl Operand)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (key,ValWord hp))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[injection Ev as <-|contradiction].
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & Byte2 & _).
apply(replay_pair_interval s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D]) ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold heap_ptr_at in H;change(heap_ptr_at s hp)in Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Layout as(_ & _ & _ & _ & HashRoom & _).
assert(Small:forall ptr,FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr) ->w2n ptr+32<=w2n cache).
{ intros ptr V;rewrite Hash in V;pose proof(HashRoom ptr V);lia. }
assert(Width:w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity).
destruct(returning_account_encoder_frame(set_locals ls(dec_clock bound))t top ret C Dst ltac:(lia)
ltac:(intros ptr V;pose proof(Small ptr V);pose proof(w2n_lt cache);lia) Run)as(buf & Buf & Globals & Words).
split.
- exists(heap_next top(n2w 128));split.
+ unfold heap_ptr_at;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next top(n2w 128))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+ split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(first[left;lia|right;pose proof(Small buf Buf);lia]).
exact(f_equal(fun m=>m w)Mem).
Qed.
End Qz1310.

Module Qz1311.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz101c Qz3 Qz1 Qz4d1 Qz45b Qz1250 Qz3d2 Qz14f Qz1247 Qz17e Qz12c8 Qz17 Qz944 Qza4 Qz2ff Qz945 Qz31f Qz7e Qz40a Qz12db Qz1235 Qz5 Qz100d Qz100a Qz4b.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Lemma replay_copy_operands args:
In args(allcalls(strlit "memcpy")replay_body) ->
exists src len,args=[Var Local(strlit "enc");src;len].
Proof.
assert(Calls:allcalls(strlit "memcpy")replay_body=
[[Var Local(strlit "enc");Op asm.Add[Var Local(strlit "vbuf");Const(n2w 40)];Var Local(strlit "w")]])
by(vm_compute;reflexivity).
rewrite Calls;intros[<-|[]];do 2 eexists;reflexivity.
Qed.

Theorem replay_copy_keeps_registry {F}(en s t:state 64 F) ws hi p args body ls rt r:
mapped en ->allocated_through(w2n ws)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "memcpy")args ->
entry_call s(strlit "memcpy")args body ls rt ->
replay_registry_interval en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
replay_registry_interval en ws hi t.
Proof.
intros Map Alloc At Here Enter (Heap & Keep) Run Flow.
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ At))as SiteMap.
destruct(quiet_call_finishes_as_return s t(strlit "memcpy")args body ls rt r
(proj1 SiteMap)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
destruct(replay_copy_operands args(allcalls_reach _ _ _ _ _ _ At Here))as(src & len & ->).
assert(Mark:replay_copy_encoding p=true).
{ unfold replay_copy_encoding,invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(replay_copy_buffer en s(w2n ws)p (proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
destruct(checked_scalar_call_argument s (strlit "memcpy")[Var Local(strlit "enc");src;len]
body ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "enc"))(proj1 SiteMap)Enter memcpy_table eq_refl eq_refl)
as(dst & -> & Addr & Destination).
change(eval s(Var Local(strlit "enc"))=Some(ValWord base))in Buffer.
rewrite Buffer in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s (strlit "memcpy")[Var Local(strlit "enc");src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len(proj1 SiteMap)Enter memcpy_table eq_refl eq_refl)
as(count & _ & _ & Length).
set(z:=set_locals ls(dec_clock s))in *.
change(mapped z)in SiteMap.
assert(Frontier:copy_frontier base+32<dimword 64).
{ unfold copy_frontier;pose proof(w2n_lt heap_limit).
assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Limit:w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(completed_memcpy_length z t base count ret SiteMap Destination Length ltac:(lia) Run)as Fits.
assert(Length':has_word z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Length).
pose proof(copied_range z t base(w2n count)ret Destination Length' ltac:(lia)ltac:(lia)Run)as Outside.
pose proof(memcpy_globals z t _ (proj1 SiteMap)Run)as Globals.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qz1311.

Module Qz1312.
Import Qz100a Qz17e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12f0 Qz1298 Qz1310 Qz126e Qz100e Qz126c Qz3d2 Qz14f Qz1311 Qz4d1 Qza4 Qz45b.
Local Definition invoke(f:funname)(p:prog 64):=match p with Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Local Definition allocate(p:prog 64):=match p with DecCall _ _ _ [Const n] _=>bool_decide(n=n2w 40)|_=>false end.
Local Example copy_shape:
inside_mark allocate(invoke(strlit "memcpy"))after_root_table=true /\
List.filter allocate(subs after_root_table)=[ProofBatch0064.Qz1298.alloc_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma prior_copy_alloc {F}(en caller:state 64 F)site xs:
lreach after_root_table en site caller ->calls_here site(strlit "memcpy")xs ->
exists s a als art val mid,lreach after_root_table en ProofBatch0064.Qz1298.alloc_site s /\
Qz7e.entry_call s(strlit "alloc")[Const(n2w 40)]a als art /\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),mid) /\
caller=set_var(strlit "enc")val(set_locals(locals s)mid) /\xs=ProofBatch0064.Qz1298.copy_args.
Proof.
intros Path Here.
assert(Mark:invoke(strlit "memcpy")site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(lexical_enclosing_site _ _ _ en caller site(proj1 copy_shape)Path Mark)as(q & s & M & Parent & Tail).
assert(In:List.In q(List.filter allocate(subs after_root_table)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Parent)|exact M]).
rewrite(proj2 copy_shape)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Tail)as[(-> & _)|(k & v & Edge & Route)];[discriminate(proj1 Here)|].
inversion Edge;subst;destruct(lreach_seq _ _ _ _ _ Route)as[(-> & _)|[At|(w & _ & At)]];[contradiction| |].
- destruct(lreach_plain2 _ _ _ _ _ _ At)as(-> & ->);destruct Here as[_ ->];do 6 eexists;repeat split;eassumption.
- pose proof(lreach_plain _ _ _ _ _ _ At)as ->;discriminate(proj1 Here).
Qed.
Theorem pair_copy_at_site {F}(u caller t:state 64 F)cache roots protect p args pc ls rt ret:
mapped u ->w2n cache<=w2n roots ->lreach after_root_table u p caller ->calls_here p(strlit "memcpy")args ->
Qz7e.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
replay_table_pair cache roots protect t.
Proof.
intros M Order At Here Enter Run History.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mc.
destruct(prior_copy_alloc u caller p args At Here)as(s & a & als & art & val & mid & Parent & Alloc & Returns & -> & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Parent))as Ms.
pose proof Alloc as(_ & _ & _ & Time).
assert(Lt:clock t<clock s)by(pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in *;lia).
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ (proj1 Ms)Alloc ProofBatch0063.Qz126c.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 40))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s))mid _ val (proj1 Ms) Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
set(bound:=set_var(strlit "enc")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(checked_scalar_call_argument bound _ _ pc ls rt _ _ _ 0%nat _ _ (proj1 Mc) Enter memcpy_table eq_refl eq_refl)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (strlit "enc",ValWord hp))(strlit "enc")=Some(ValWord dst))in Ev;rewrite FLOOKUP_UPDATE in Ev;cbn in Ev;injection Ev as <-.
destruct(checked_scalar_call_argument bound _ _ _ ls rt _ _ _ 2%nat _ _ (proj1 Mc) Enter memcpy_table eq_refl eq_refl)
as(count & _ & _ & Len).
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & Byte2 & _).
apply(replay_pair_interval s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D]) ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold heap_ptr_at in H;change(heap_ptr_at s hp)in Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
set(z:=set_locals ls(dec_clock bound))in *.
assert(Frontier:copy_frontier top+32<dimword 64).
{ unfold copy_frontier;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(completed_memcpy_length z t top count ret Mc Dst Len ltac:(lia) Run)as Fits.
assert(Length:has_word z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(copied_range z t top(w2n count)ret Dst Length ltac:(lia)ltac:(lia)Run)as Words.
pose proof(memcpy_globals z t _ (proj1 Mc)Run)as Globals.
split.
- exists(heap_next top(n2w 40));split.
+ unfold heap_ptr_at;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next top(n2w 40))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+ split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(left;lia);exact(f_equal(fun m=>m w)Mem).
Qed.
End Qz1312.

Module Qz1313.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12f0 Qz130c Qz12ef Qzea6 Qz891 Qz97e Qz2f0 Qz5f2 Qz60f Qz436.
Import Qz1310 Qz1312 Qz12a4 Qz12a0 Qz1a2.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_buffer_or_trie f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["u256_to_be_min";"rlp_encode_bytes";"mpt_set";"mpt_root"]).
Local Lemma remaining_pair_cases f:remaining_pair_writer f=true ->replay_witness_reader f=true \/f=strlit "mpt_from_witness" \/f=strlit "encode_account" \/f=strlit "memcpy" \/replay_buffer_or_trie f=true.
Proof.
intros Check;pose proof Check as Family;unfold remaining_pair_writer in Family;apply Bool.andb_true_iff in Family as[Family _].
unfold replay_call_family in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f.
cbn[List.map]in In;repeat(destruct In as[<-|In];[vm_compute in Check |- *;intuition discriminate|]);contradiction.
Qed.
Theorem replay_other_pair_frames {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
lreach replay en after_root_table u ->w2n cache+88<=w2n roots ->
forall p f args,replay_buffer_or_trie f=false ->remaining_pair_writer f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Begin)))as Mu.
intros p f args Other Family Here;destruct(remaining_pair_cases f Family)as[Reader|[Constructor|[Encode|[MemCopy|Writer]]]].
5:congruence.
4:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(pair_copy_at_site u s t cache roots (old_cache_words cache)p args pc ls rt ret Mu ltac:(lia) Site Here Enter Run History). }
3:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(pair_account_encoding start en u s t cache roots (old_cache_words cache)ws lo hi p args pc ls rt ret M En Layout Early ltac:(lia) Begin Site Here Enter Run History). }
2:{ subst f;intros s pc ls rt ret t Site Own Enter Run _.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Site)))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qz12a4.reached_witness_constructor_arenas start s p args 0 M B P S Actual(N.le_0_l _)Here)as(hp & fp & sp & Ptr & Ord).
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qz12a4.witness_constructor_decl)Lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(replay_pair_interval s t cache roots (old_cache_words cache)ltac:(lia) Own D Byte).
intros top Hp Cap Bound;unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
destruct(returning_replay_preserves_older_words(set_locals ls(dec_clock s))t hp fp sp ret Ms Ptr Ord Run)as(Ht & Words).
split;[exact Ht|intros a Lo Hi;apply Words;[|exact Hi]].
destruct Layout as(Floor & _);change(w2n sponge_frontier)with 2701132496 in Floor;lia. }
intros s pc ls rt ret t Site Own Enter Run _.
destruct Layout as(Floor & _ & _ & Nib & _).
apply(replay_pair_witness_read start s t cache roots (old_cache_words cache)p f args pc ls rt ret M B Constants P S ltac:(lia)
ltac:(intros ptr Found;pose proof(Nib ptr Found);lia)ltac:(lia)Reader
(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Site))) Here Own Enter Run).
Qed.

Theorem replay_remaining_pair_frames {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
lreach replay en after_root_table u ->w2n cache+88<=w2n roots ->
(forall p f args,replay_buffer_or_trie f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args) ->
forall p f args,remaining_pair_writer f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order Writers p f args Family Here.
destruct(replay_buffer_or_trie f)eqn:Kind;[exact(Writers p f args Kind Here)|exact(replay_other_pair_frames start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order p f args Kind Family Here)].
Qed.

Theorem initialized_replay_pair_at_site {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
truncate_row en cache row ->table_bytes row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot en bs 72(table_address row) ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
replay_item_inputs en cache ->
(forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
replay_buffer_or_trie f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "cache")cache /\has_word caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\replay_table_pair cache roots(old_cache_words cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Writers D1 D2 At.
destruct(initialized_replay_pair en caller cache row bs q(path_mapped _ _ _ _ M En)H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & u & roots & Copy & Root & C & R & Order & Mu & Init & Tail).
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Copy Root)as Begin.
exists roots;split;[exact(replay_cache_local copied caller cache _ C(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Root Tail))|split;[exact(root_table_local u caller roots _ R Tail)|split;[exact Order|]]].
eapply(replay_pair_history start en copied u cache roots(old_cache_words cache)M B En Copy Root C R ltac:(lia) Init Items);[|exact Tail].
exact(replay_remaining_pair_frames start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order
(fun p f args Mark Here=>Writers u roots p f args Begin R Mark Here)).
Qed.
End Qz1313.

Module Qz1314.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz12db Qz12c8 Qz1235 Qz100d Qz101c Qz3af Qz3da Qz3b0 Qza4 Qz4d1 Qz31f Qz7e Qz19d Qz2ff Qz162 Qz4b Qz40a Qz17 Qz3 Qz5 Qz1 Qz196 Qz46 Qzff0.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Definition vbuf_offset off:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w off)].

Local Lemma vbuf_offset_eval {F}(s:state 64 F)base off:
has_word s(strlit "vbuf")base ->
eval s(vbuf_offset off)=Some(ValWord(base+n2w off)%w).
Proof.
intro Buffer;cbn[vbuf_offset eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Definition vbuf_rlp_destination:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w 8);Const(n2w 32)].

Local Lemma vbuf_rlp_destination_eval {F}(s:state 64 F)base:
has_word s(strlit "vbuf")base ->
eval s vbuf_rlp_destination=Some(ValWord(base+n2w 40)%w).
Proof.
intro Buffer;cbn[vbuf_rlp_destination eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord(base+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.

Local Example replay_value_destinations:
(forall args,In args(allcalls(strlit "u256_to_be_min")replay_body) ->
exists v,args=[v;vbuf_offset 8]) /\
(forall args,In args(allcalls(strlit "rlp_encode_bytes")replay_body) ->
exists n,args=[vbuf_rlp_destination;vbuf_offset 8;n]).
Proof.
assert(Scalar:allcalls(strlit "u256_to_be_min")replay_body=[[Var Local(strlit "v");vbuf_offset 8]])by(vm_compute;reflexivity).
assert(String:allcalls(strlit "rlp_encode_bytes")replay_body=[[vbuf_rlp_destination;vbuf_offset 8;Var Local(strlit "n")]])by(vm_compute;reflexivity).
split;intros args Present.
- rewrite Scalar in Present;destruct Present as[<-|[]];eexists;reflexivity.
- rewrite String in Present;destruct Present as[<-|[]];eexists;reflexivity.
Qed.

Theorem replay_scalar_encoding_keeps_registry {F}(en s t:state 64 F) ws hi p args body ls sh ret:
mapped en ->allocated_through(w2n ws)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "u256_to_be_min")args ->
entry_call s(strlit "u256_to_be_min")args body ls sh ->
replay_registry_interval en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Alloc At Here (values & Values & Lookup & _) (Heap & Keep) Run.
pose proof(path_code _ _ (proj1 Map) _ _ (lreach_reached _ _ _ _ At))as Code.
destruct(proj1 replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(value & ->).
assert(Mark:replay_value_encoding p=true).
{ unfold replay_value_encoding;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(replay_value_buffer en s(w2n ws)p (proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
cbn[OPT_MMAP]in Values;rewrite(vbuf_offset_eval s base 8 Buffer)in Values.
destruct(eval s value)as[val|]in Values;[injection Values as <-|discriminate Values].
assert(Decl:FLOOKUP guest_table(strlit "u256_to_be_min")=
Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],
(function_body guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
set(dst:=(base+n2w 8)%w)in *.
assert(Destination:has_word(set_locals
(FEMPTY |+ (strlit "a",val) |+ (strlit "out",ValWord dst))(dec_clock s))(strlit "out")dst).
{ unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fit:w2n dst=w2n base+8).
{ unfold dst;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia. }
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in * end.
destruct(scalar_bytes_output entry t dst ret Code Destination
ltac:(pose proof(w2n_lt heap_limit);lia) Run)as(length & Word & Bnd & Globals & Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.

Theorem replay_rlp_encoding_keeps_registry {F}(en s t:state 64 F) ws hi p args body ls sh ret:
mapped en ->allocated_through(w2n ws)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "rlp_encode_bytes")args ->
entry_call s(strlit "rlp_encode_bytes")args body ls sh ->
replay_registry_interval en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Alloc At Here (values & Values & Lookup & _) (Heap & Keep) Run.
pose proof(path_mapped _ _ _ _ Map (lreach_reached _ _ _ _ At))as M.
destruct(proj2 replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(n & ->).
assert(Mark:replay_value_encoding p=true).
{ unfold replay_value_encoding;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(replay_value_buffer en s(w2n ws)p (proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
cbn[OPT_MMAP]in Values;rewrite(vbuf_rlp_destination_eval s base Buffer),(vbuf_offset_eval s base 8 Buffer)in Values.
destruct(eval s n)as[val|]in Values;[injection Values as <-|discriminate Values].
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_bytes")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(function_body guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool eqn:Shape in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Tests);apply bool_decide_spec in Tests;cbn[List.map]in Tests.
destruct(rel_cons _ _ _ _ Tests)as(a & as0 & Eq & _ & Tail);injection Eq as <- <-.
destruct(rel_cons _ _ _ _ Tail)as(b & bs0 & Eq' & _ & Rest);injection Eq' as <- <-.
destruct(rel_cons _ _ _ _ Rest)as(c & cs0 & Eq'' & LengthShape & _);injection Eq'' as <- <-.
cbn[snd]in LengthShape;destruct(shaped_one val(eq_sym LengthShape))as(length & ->).
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in * end.
set(dst:=(base+n2w 40)%w)in *.
assert(Destination:has_word entry(strlit "dst")dst).
{ unfold entry,has_word;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Length:has_word entry(strlit "n")length).
{ unfold entry,has_word;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Fit:w2n dst=w2n base+40).
{ unfold dst;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia. }
assert(Room:w2n heap_limit+128<dimword 64)by(vm_compute;reflexivity).
destruct(completed_bytes_output entry t dst length ret M Destination Length ltac:(lia) Run)
as(bytes & Positive & Width & Value & Globals & Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qz1314.

Module Qz1315.
Import Qz101c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1314 Qz12db Qz1297 Qz3af Qz3da Qz46.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition storage_buffer_writer f:=bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes").
Local Example scalar_decl:FLOOKUP guest_table(strlit "u256_to_be_min")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be_min,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example string_decl:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some(
[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem storage_buffer_writes_above {F}(en s t:state 64 F)base p f args pc ls rt ret:
mapped en ->lreach replay en p s ->storage_buffer_writer f=true ->calls_here p f args ->
has_word s(strlit "vbuf")base ->w2n base+96<=w2n heap_limit ->
Qz7e.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M At Writer Here Buf Room Enter Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Ms.
assert(Width:w2n heap_limit+168<dimword 64)by(vm_compute;reflexivity).
unfold storage_buffer_writer in Writer;apply orb_true_iff in Writer as[N|N];apply bool_decide_spec in N;subst f.
- destruct(proj1 Qz1314.replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(value & ->).
destruct(checked_scalar_call_argument s _ _ pc ls rt _ _ _ 1%nat _ _ (proj1 Ms)Enter scalar_decl eq_refl eq_refl)as(dst & -> & E & D).
rewrite(Qz1314.vbuf_offset_eval s base 8 Buf)in E;injection E as <-.
pose proof(frame_slot_offset base 8 ltac:(lia))as Fit.
destruct(scalar_bytes_output(set_locals ls(dec_clock s))t _ ret(proj1 Ms)D ltac:(lia) Run)
as(n & Val & Range & Globals & Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
- destruct(proj2 Qz1314.replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(n & ->).
destruct(checked_scalar_call_argument s _ _ pc ls rt _ _ _ 0%nat _ _ (proj1 Ms)Enter string_decl eq_refl eq_refl)as(dst & -> & E & D).
rewrite(Qz1314.vbuf_rlp_destination_eval s base Buf)in E;injection E as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat _ _ (proj1 Ms)Enter string_decl eq_refl eq_refl)as(count & _ & _ & Len).
pose proof(frame_slot_offset base 40 ltac:(lia))as Fit.
destruct(completed_bytes_output(set_locals ls(dec_clock s))t _ count ret Ms D Len ltac:(lia)Run)
as(bytes & Pos & End & Val & Globals & Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
Qed.
End Qz1315.

Module Qz1316.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12f0 Qz1228.
(** Both tables, including the free lists and journal links, fit below a
    fixed buffer. The actual heap pointer can advance during the storage pass. *)
Definition resident_tables {F} primary secondary (protect:word 64->Prop) fence(s:state 64 F):Prop:=
exists r peer,table_address r=primary /\table_address peer=secondary /\table_bytes r=20 /\table_bytes peer=20 /\
truncate_row s fence r /\truncate_row s fence peer /\apart_from(instance_segments peer)r /\
forall a,protect a ->separated_row_word fence r a /\separated_row_word fence peer a.
Definition bounded_replay_tables {F} primary secondary protect fence(s:state 64 F):=
allocated_through(w2n fence)(globals s) /\resident_tables primary secondary protect fence s.
Lemma bound_replay_tables {F} primary secondary protect fence(s:state 64 F):
heap_ptr_at s fence ->replay_table_pair primary secondary protect s ->bounded_replay_tables primary secondary protect fence s.
Proof.
intros Hp(hp & a & b & H & L & Rest);unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
split;[exists fence;exact(conj Hp(conj(N.le_refl _)L))|exists a,b;exact Rest].
Qed.
Lemma bounded_tables_owned {F} primary secondary protect fence(s:state 64 F):
bounded_replay_tables primary secondary protect fence s ->replay_table_pair primary secondary protect s.
Proof.
intros((top & H & Grow & Limit) & a & b & A & B & X & Y & R & Q & Apart & P).
exists top,a,b;split;[exact H|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[exact(cache_heap_advance _ fence top _ R Grow)|split;[exact(cache_heap_advance _ fence top _ Q Grow)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply separated_word_later;eassumption.
Qed.
Lemma resident_tables_frame {F} primary secondary protect fence(s t:state 64 F):
resident_tables primary secondary protect fence s ->memaddrs t=memaddrs s ->be t=be s ->
(forall r,truncate_row s fence r ->(table_address r=primary \/table_address r=secondary) ->
forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
resident_tables primary secondary protect fence t.
Proof.
intros(a & b & A & B & X & Y & R & Q & Apart & P) D Byte Frame.
exists a,b;split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(truncate_row_segments s t fence a R D Byte(Frame a R(or_introl A))).
- exact(truncate_row_segments s t fence b Q D Byte(Frame b Q(or_intror B))).
Qed.
Lemma bounded_older_frame {F} primary secondary protect fence(s t:state 64 F):
bounded_replay_tables primary secondary protect fence s ->allocated_through(w2n fence)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
bounded_replay_tables primary secondary protect fence t.
Proof.
intros(_ & R) H D B Keep;split;[exact H|apply(resident_tables_frame _ _ _ _ s t R D B)].
intros row Rdy Eq base size addr Seg Cell;apply Keep;exact(proj2(replay_segment_interval s fence row base size addr(proj1 Rdy)Seg Cell)).
Qed.
Lemma bounded_tables_frame {F} primary secondary protect fence(s t:state 64 F):
state_frame t=state_frame s ->bounded_replay_tables primary secondary protect fence s ->bounded_replay_tables primary secondary protect fence t.
Proof.
intros E Own;apply(bounded_older_frame _ _ _ _ s t Own).
- rewrite(f_equal (@globals 64 F)E : globals t=globals s);exact(proj1 Own).
- exact(f_equal (@memaddrs 64 F)E).
- exact(f_equal (@be 64 F)E).
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qz1316.

Module Qz1317.
Import Qz100d Qz4b Qz1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f4 Qz5da Qz31a Qz5dc Qz316 Qz5dd Qz78e Qz31f Qz40a Qz7e Qz19d Qz5 Qz3 Qz4d1.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import Parameters.
Import Qz129c Qz12c9 Qz1311 Qz12c8 Qz12db Qz101c Qz1247 Qz100a Qz3d2 Qz17e Qz1250 Qz2ff Qz14f Qz17.
Local Abbreviation replay_body:=storage_pass_loop.

Local Example pass_heap_checks:
check_marks [] replay_body=true /\writes_other_heap replay_body=true /\
excludes_site mem_init_mark after_memory_init replay_body=true /\
List.forallb(excluded_entry replay_writes_destination writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem storage_pass_heap_floor {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct pass_heap_checks as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached replay_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor replay_body en floor Code NoReset replay_writes_destination
Table Marks Pure Alloc p s Site Observer).
Qed.

Theorem storage_copy_above_buffer {F}(en caller t:state 64 F)(fence:word 64)p args pc ls rt ret:
mapped en ->allocated_through(w2n fence)(globals en) ->lreach storage_pass_loop en p caller ->
calls_here p(strlit "memcpy")args ->Qz7e.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
globals t=globals caller /\forall a,w2n a+8<=w2n fence ->memory t a=memory caller a.
Proof.
intros M H At Here Enter Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mc.
assert(Mark:replay_copy_encoding p=true)by(unfold replay_copy_encoding,invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Placed:placed_lexical_buffer caller(strlit "enc")40(w2n fence)).
{ apply(lexical_allocated_buffer storage_pass_loop en(strlit "enc")40(w2n fence)replay_copy_encoding p caller(proj1 M)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity));[|exact At|exact Mark].
intros q s Site;destruct q;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(storage_pass_heap_floor en s (w2n fence) _ (proj1 M) H(lreach_reached _ _ _ _ Site) _);vm_compute;reflexivity. }
destruct Placed as(base & Buf & Low & Extent).
assert(Args:List.nth_error args 0=Some(Var Local(strlit "enc"))).
{ pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in (allcalls(strlit "memcpy")storage_pass_loop)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]];reflexivity. }
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Mc)Enter memcpy_table eq_refl Args)as(dst & -> & E & D).
change(has_word caller(strlit "enc")dst)in E;unfold has_word in E,Buf;rewrite Buf in E;injection E as <-.
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in (allcalls(strlit "memcpy")storage_pass_loop)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]].
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 2%nat _ _ (proj1 Mc)Enter memcpy_table eq_refl eq_refl)as(count & _ & _ & Len).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Frontier:copy_frontier base+32<dimword 64).
{ unfold copy_frontier;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(completed_memcpy_length z t base count ret Mc D Len ltac:(lia) Run)as Fits.
assert(Length:has_word z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(copied_range z t base(w2n count)ret D Length ltac:(lia)ltac:(lia)Run)as Words.
split;[exact(memcpy_globals z t _ (proj1 Mc)Run)|intros a Bound;apply Words;left;lia].
Qed.
End Qz1317.

Module Qz1318.
Import Qz101c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1315 Qz129c Qz1316 Qz1317.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition storage_pass_calls f:=replay_readers f||storage_buffer_writer f||bool_decide(f=strlit "alloc")||
bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "mpt_set").
Local Example checked_storage_calls:normal_region_check(normal_call_leaf storage_pass_calls)storage_pass_calls storage_pass_loop=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_tables_on_pass {F}(en u:state 64 F)cache roots protect buf:
mapped en ->lreach replay en storage_pass_loop u ->has_word u(strlit "vbuf")buf ->w2n buf+96<=w2n heap_limit ->
bounded_replay_tables cache roots protect buf u ->
(forall p args,calls_here p(strlit "mpt_set")args ->returning_site_frame storage_pass_loop u
(bounded_replay_tables cache roots protect buf)p(strlit "mpt_set")args) ->
forall q caller,lreach storage_pass_loop u q caller ->bounded_replay_tables cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Loop))as Mu.
apply(checked_returning_calls storage_pass_loop u _ storage_pass_calls checked_storage_calls);[exact(bounded_tables_frame _ _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Run.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Ms.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(bounded_tables_frame _ _ _ _ s t);
[exact(ProofBatch0063.Qz123a.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(storage_buffer_writer f)eqn:Encoder.
{ assert(HereBuf:has_word s(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop u p s (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked))) At);exact Buf. }
destruct(storage_buffer_writes_above en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold storage_pass_calls in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp & H & Bound & Lim).
destruct(returning_replay_allocation s t (strlit "alloc") vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top & Ptr & Grow & Limit) & Words).
apply(bounded_older_frame _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(storage_copy_above_buffer u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run).
Qed.
End Qz1318.

Module Qz1319.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1315 Qz129c Qz129e Qz126e Qz100e Qz12db.
Local Definition buf_decl(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example buffers_checked:inside_mark buf_decl replay_value_encoding after_root_table=true /\
List.filter buf_decl(subs after_root_table)=[storage_buf_binding] /\
List.filter replay_value_encoding(subs ProofBatch0064.Qz129e.after_pass)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem storage_encoder_buffer_origin {F}(en caller:state 64 F)p:
lreach after_root_table en p caller ->replay_value_encoding p=true ->
exists s a als art val t,lreach after_root_table en storage_buf_binding s /\Qz7e.entry_call s(strlit "alloc")[Const(n2w 96)]a als art /\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals s)t))in
lreach after_root_table en storage_pass_loop loop_start /\lreach storage_pass_loop loop_start p caller.
Proof.
intros Site Target.
destruct(lexical_enclosing_site buf_decl replay_value_encoding after_root_table en caller p(proj1 buffers_checked)Site Target)
as(q & s & Mark & At & Path).
assert(Seen:List.In q(List.filter buf_decl(subs after_root_table)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 buffers_checked))in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & v & Edge & From)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Pass;inversion Edge;subst.
do 6 eexists;split;[exact At|split;[eassumption|split;[eassumption|]]].
destruct(lreach_first _ _ _ _ From)as[(-> & _)|(q & st & E & Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass E)as Pair;inversion E;subst.
match goal with Eq:eval _ (Const _) = Some _ |- _=>cbn[eval]in Eq;injection Eq as <- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(v & Done & Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter replay_value_encoding(subs ProofBatch0064.Qz129e.after_pass)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 buffers_checked))in Absent;contradiction.
Qed.
End Qz1319.

Module Qz131a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1315 Qz1316 Qz1318 Qz129c Qz129e Qz1319 Qz126c Qz31c Qz12db Qz4d1 Qz101c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem pair_storage_encoding {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en after_root_table u ->lreach after_root_table u p caller ->
storage_buffer_writer f=true ->calls_here p f args ->Qz7e.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
(forall fence q args,calls_here q(strlit "mpt_set")args ->
returning_site_frame after_root_table u(bounded_replay_tables cache roots protect fence)q(strlit "mpt_set")args) ->
replay_table_pair cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin At)as Route.
assert(Mark:replay_value_encoding p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(storage_encoder_buffer_origin u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(path_code _ _ (proj1 M) _ _(lreach_reached _ _ _ _(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0063.Qz126c.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
change(heap_ptr_at s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in *.
pose proof(bound_replay_tables cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old & H & _ & Lim);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:allocated_through(w2n hp)(globals beg)).
{ exists(heap_next hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
assert(Init:bounded_replay_tables cache roots protect hp beg)
by(exact(bounded_older_frame _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:has_word beg(strlit "vbuf")hp)by(unfold beg,has_word;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:bounded_replay_tables cache roots protect hp caller).
{ eapply(storage_tables_on_pass en beg cache roots protect hp M(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin Visit)Buf ltac:(lia) Init);[|exact Tail].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec;exact(Trie hp q as0 Call st b ls0 rt0 r z (ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Visit Path) Current In Exec). }
assert(Local:has_word caller(strlit "vbuf")hp)by(unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop beg p caller (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked))) Tail);exact Buf).
destruct(storage_buffer_writes_above en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia) Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(bounded_tables_owned _ _ _ hp).
apply(bounded_older_frame _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End Qz131a.

Module Qz131b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12f0 Qz130c Qz12ef Qzea6 Qz891 Qz97e Qz2f0 Qz5f2 Qz60f Qz436.
Import Qz1310 Qz1312 Qz12a4 Qz12a0 Qz1a2.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1313 Qz131a Qz1316 Qz1315.
Theorem buffer_pair_from_trie_frames {F}(en:state 64 F)cache:
mapped en ->
(forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->calls_here p f args ->forall fence,
returning_site_frame after_root_table u(bounded_replay_tables cache roots(old_cache_words cache)fence)p f args) ->
forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
replay_buffer_or_trie f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args.
Proof.
intros M Trie.
intros u roots p f args Begin R Family Here s pc ls rt ret t At Own Enter Run History.
assert(Cases:storage_buffer_writer f=true \/ f=strlit "mpt_set" \/ f=strlit "mpt_root").
{ unfold replay_buffer_or_trie in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
repeat(destruct In as[<-|In];[vm_compute;tauto|]);contradiction. }
destruct Cases as[Encoder|Writer].
- apply(pair_storage_encoding en u s t cache roots (old_cache_words cache)p f args pc ls rt ret M
Begin At Encoder Here Enter Run History).
intros fence site operands Call;exact(Trie u roots site _ operands Begin R(or_introl eq_refl)Call fence).
- pose proof Own as(hp & a & b & Ptr & Rest).
apply(bounded_tables_owned _ _ _ hp).
exact(Trie u roots p f args Begin R Writer Here hp s pc ls rt ret t At(bound_replay_tables _ _ _ hp s Ptr Own)Enter Run).
Qed.

Theorem replay_pair_from_trie_frames {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
truncate_row en cache row ->table_bytes row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot en bs 72(table_address row) ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
replay_item_inputs en cache ->
(forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->calls_here p f args ->forall fence,
returning_site_frame after_root_table u(bounded_replay_tables cache roots(old_cache_words cache)fence)p f args) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "cache")cache /\has_word caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\replay_table_pair cache roots(old_cache_words cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Trie.
apply(initialized_replay_pair_at_site start en caller cache row bs ws lo hi q M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items).
exact(buffer_pair_from_trie_frames en cache(path_mapped _ _ _ _ M En)Trie).
Qed.
End Qz131b.

Module Qz131c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz3 Qz17 Qz2ff Qz944 Qz60f Qz945 Qz31f Qz7e Qz40a Qz1233 Qzea6 Qz130f Qz1239 Qz12a4 Qz1311 Qz123a Qz1235 Qz12ee Qz1314 Qz12ef Qz5f2 Qz5 Qz100d Qz1d.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_registry_writers(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_set";"mpt_set";"mpt_root"]).

Definition replay_registry_writer_frames {F}(en:state 64 F) ws hi:Prop:=
forall p f args,replay_registry_writers f=true ->calls_here p f args ->
preserves_lexical_invocation replay_body en (replay_registry_interval en ws hi)p f args.

Local Lemma replay_registry_family f:
replay_call_family f=true ->
replay_readers f=true \/ replay_allocators f=true \/
f=strlit "mpt_from_witness" \/ f=strlit "u256_to_be_min" \/
f=strlit "rlp_encode_bytes" \/ f=strlit "memcpy" \/ f=strlit "encode_account" \/ replay_witness_reader f=true \/ replay_registry_writers f=true.
Proof.
unfold replay_call_family;intro Family.
apply existsb_exists in Family as(name & Seen & Equal);apply bool_decide_spec in Equal;subst f.
cbn[List.map]in Seen.
repeat(destruct Seen as[<-|Seen];[vm_compute;tauto|]);contradiction.
Qed.

Local Example replay_registry_encoders_quiet:
evm_quiet_fn(strlit "u256_to_be_min")=true /\evm_quiet_fn(strlit "rlp_encode_bytes")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_interval_at_call {F}(start en fin:state 64 F)ws lo hi upper lower outcome p f args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n upper ->
allocated_through(w2n upper)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en upper hi) ->
replay_call_family f=true ->calls_here p f args ->
(replay_registry_writers f=true ->preserves_lexical_invocation replay_body en (replay_registry_interval en upper hi)p f args) ->
preserves_lexical_invocation replay_body en (replay_registry_interval en upper hi)p f args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Optional Family Here Writers.
pose proof(path_mapped _ _ _ _ Map Scope)as EntryMap.
destruct(replay_registry_family f Family)as[Reader|[Allocator|[Constructor|[Scalar|[Rlp|[Copy|[Account|[WitnessReader|Writer]]]]]]]].
- apply lexical_invocation_from_reached;exact(replay_reader_keeps_registry en upper hi p f args(proj1 EntryMap)Reader).
- apply lexical_invocation_from_reached;exact(replay_allocator_keeps_registry en upper hi p f args EntryMap Allocator).
- subst f;apply lexical_invocation_from_reached.
exact(replay_constructor_keeps_registry start en fin upper hi lower outcome p args
Map Base Standalone Saved Scope Whole Low Hi Here).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(quiet_call_finishes_as_return s t(strlit "u256_to_be_min")args body ls rt r
(lreach_code _ _ _ _ (proj1 EntryMap)At)(proj1 replay_registry_encoders_quiet)Enter Run Flow)as(ret & ->).
exact(replay_scalar_encoding_keeps_registry en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(quiet_call_finishes_as_return s t(strlit "rlp_encode_bytes")args body ls rt r
(lreach_code _ _ _ _ (proj1 EntryMap)At)(proj2 replay_registry_encoders_quiet)Enter Run Flow)as(ret & ->).
exact(replay_rlp_encoding_keeps_registry en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(replay_copy_keeps_registry en s t upper hi p args body ls rt r
EntryMap Alloc At Here Enter Own Run Flow).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(replay_account_encoding_interval start en s t ws lo hi upper p args body ls rt r
Map Scope Layout Ceiling Alloc At Here Enter Own Run Flow).
- exact(replay_witness_read_keeps_registry en upper hi p f args(proj1 EntryMap)WitnessReader Here Optional).
- exact(Writers Writer).
Qed.
Theorem replay_interval_from_writers {F}(start en fin:state 64 F)ws lo hi upper lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n upper ->
allocated_through(w2n upper)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en upper hi) ->
replay_registry_writer_frames en upper hi ->
replay_registry_call_frames en upper hi.
Proof.
intros M B P S At Run Low Hi Layout Ceiling Alloc Opt Writers p f args Family Here.
exact(replay_interval_at_call start en fin ws lo hi upper lower outcome p f args M B P S At Run Low Hi Layout Ceiling Alloc Opt Family Here
(fun Writer=>Writers p f args Writer Here)).
Qed.

Theorem replay_registry_frames_from_writers {F}(start en fin:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en ws hi) ->
replay_registry_writer_frames en ws hi ->
replay_registry_call_frames en ws hi.
Proof. exact(replay_interval_from_writers start en fin ws lo hi ws lower outcome). Qed.
End Qz131c.

Module Qz131d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz975 Qz50f Qz2a0 Qz3 Qz1 Qz12c7 Qzfb8 Qz436 Qz97e Qz2f0 Qz891 Qz17 Qz9e3 Qz2ff Qz60f Qz3c Qz19d Qz31f Qz7e Qz51 Qz40a Qzea6 Qz12cf Qz1239 Qz12ee Qz12d1 Qz131c Qz1235 Qz5f2 Qz1a3 Qz5 Qz100d Qz1d Qzbff Qz1a2.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation leaf_body:=(function_body guestFn_ws_account_leaf).
Import Qz12d2.
Theorem replay_optional_account_frame_on_return {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->
registered_witness_layout start en ws lo hi ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en ws hi).
Proof.
intros M B Constants P S At Run Low (Sponge & _ & _ & Nibble & _) Hi Alloc.
exact(scoped_optional_account_frame_on_return false start en final ws hi lower outcome M B Constants P S At Run Low Sponge Nibble Hi Alloc).
Qed.

Theorem replay_registry_frames_at_initialized_entry {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
replay_registry_writer_frames en ws hi ->replay_registry_call_frames en ws hi.
Proof.
intros Map Base Constants Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Writers.
exact(replay_registry_frames_from_writers start en final ws lo hi lower outcome
Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc
(replay_optional_account_frame_on_return start en final ws lo hi lower outcome
Map Base Constants Standalone Saved Scope Whole Low Layout Ceiling Alloc)Writers).
Qed.
End Qz131d.

Module Qz131e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz3 Qz8c1 Qz17 Qz2ff Qz60f Qz51 Qz19d Qz31f Qz7e Qz466 Qz1233 Qzea6 Qz12a4 Qz12ab Qz1235 Qz5f2 Qz5 Qz8cd Qz100d Qz1d Qz162 Qz4b Qz12ae.

Open Scope N_scope.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Opaque evaluate guest_table.

Import Qz12a8 Qz12af Qz12b0 Qz124b Qz436.

Import panProps.
Import SourceSemantics.
Import Qz12b1 Qz131d Qz131c Qz97e Qz2f0 Qz22 Qz437 Qz865 Qz869 Qz40a.

Definition replay_entry_writers {F}(start:state 64 F):Prop:=
forall en,reached Qz1d.entry_call start replay_body en ->
exists ws hp lo hi,
w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\w2n ws+8<=w2n hp /\hi<=w2n ws /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
registered_witness_layout start en ws lo hi /\replay_registry_writer_frames en ws hi.

Theorem replay_registry_from_writers {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
replay_entry_writers start ->replay_path_registry start.
Proof.
intros M B Constants Pr Sv Registry.
intros en At;destruct(Registry en At)as(ws & hp & lo & hi & Floor & Room & Heap & Limit & Fit & Hi & Ws & Layout & Frames).
exists ws,hp,lo,hi;split;[exact Floor|split;[lia|split;[exact Heap|split;[exact Limit|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
destruct(evaluate(replay_body,en))as[res fin]eqn:Run.
assert(Small:88<=hi)by(change(w2n sponge_frontier)with 2701132496 in Room;lia).
assert(Alloc:allocated_through(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
exact(replay_registry_frames_at_initialized_entry start en fin ws lo hi 0 res M B
Constants Pr Sv At Run(N.le_0_l _)Small Layout Hi
Alloc Frames).
Qed.
End Qz131e.

Module Qz131f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz131b Qz130d Qz1316 Qz131e Qz131c Qzea6 Qz2f0 Qz97e Qz5f2 Qz60f Qz436 Qz1233 Qz130c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition trie_writer f:=f=strlit "mpt_set" \/ f=strlit "mpt_root".
Definition replay_trie_table_frames {F}(en:state 64 F)cache:Prop:=
forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
trie_writer f ->calls_here p f args ->forall fence,
returning_site_frame after_root_table u(bounded_replay_tables cache roots(old_cache_words cache)fence)p f args.
Definition replay_source_tables {F}(en:state 64 F)cache:Prop:=
exists bs row,truncate_row en cache row /\table_bytes row=20 /\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
leaf_table_slot en bs 72(table_address row) /\replay_item_inputs en cache.
Theorem replay_registry_from_trie_frames {F}(start en:state 64 F)ws cache lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
hi<=w2n ws ->w2n ws<=w2n cache ->registered_witness_layout start en ws lo hi ->replay_source_tables en cache ->
replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
replay_registry_writer_frames en ws hi.
Proof.
intros M B Constants P S En H Al Lim Hi Older Layout(bs & row & Row & Size & Bs & Slot & Items) Tables Trie.
assert(Setters:replay_pair_at_setters en cache).
{ intros p caller args At Here;eapply(replay_pair_from_trie_frames start en caller cache row bs ws lo hi p M B Constants P S En H Al Lim
Row Size Bs Slot Layout ltac:(lia) Items Tables);[| |exact At];intros ->;discriminate(proj1 Here). }
intros p f args Family Here.
unfold replay_registry_writers in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[|apply Trie;[left;reflexivity|exact Here]|apply Trie;[right;reflexivity|exact Here]].
pose proof(proj1 Layout)as Floor;change(w2n sponge_frontier)with 2701132496 in Floor.
exact(replay_set_registry start en cache ws hi M B En ltac:(lia) ltac:(lia) Older Items Setters p args Here).
Qed.
End Qz131f.

Module Qz1320.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12dc Qz126e Qz12c8 Qz100e Qz101c Qz101b Qz93e Qz129d Qz316 Qz17 Qze15 Qz2f9.
Import Qz4d1.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation mark:=ProofBatch0064.Qz12dc.block_root_allocation.
Local Definition inside_root (p:prog 64):=match p with
|Call _ f [Var Local k;Var Local arg] |DecCall _ _ f [Var Local k;Var Local arg] _=>
bool_decide(f=strlit "mpt_root") && bool_decide(k=strlit "mpt") && bool_decide(arg=strlit "root")|_=>false end.
Definition storage_root_allocation:=Eval vm_compute in List.hd Skip(List.filter mark(subs replay)).
Local Definition following:=match storage_root_allocation with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Definition call_root:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark inside_root replay=true /\List.filter mark(subs replay)=[storage_root_allocation] /\allcalls(strlit "mpt_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem checked_storage_digest_allocation {F}(origin:prog 64)(en caller:state 64 F)p:
inside_mark mark inside_root origin=true ->List.filter mark(subs origin)=[storage_root_allocation] ->
mapped en ->lreach origin en p caller ->calls_here p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach origin en storage_root_allocation before /\clock caller<clock before /\heap_ptr_at before upper /\
has_word caller(strlit "root")upper /\heap_ptr_at caller(heap_next upper(n2w 32)) /\
memory caller=memory before /\memaddrs caller=memaddrs before /\be caller=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof.
intros Check Marks M At Here.
assert(Mark:inside_root p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(lexical_enclosing_site mark inside_root origin en caller p Check At Mark)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter mark(subs origin)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq call_root following))before p caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(pc & al & ar & value & last & Allocation & Run & _ & Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Direct|(mid & _ & After)]];[contradiction Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q & u & E & _)];[|inversion E].
pose proof(lreach_code _ _ _ _ (proj1 M)Visit)as Code.
destruct(checked_scalar_call_argument before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.Qz129d.alloc_decl eq_refl eq_refl)
as(bytes & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper & Hp & Grow & Lim & -> & Mem & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Earlier:clock last<clock before).
{ destruct Allocation as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_locals dec_clock set_clock]in *;lia. }
exists before,upper;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[reflexivity|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]]].
- unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(heap_next upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.


Theorem storage_digest_after_tables {F}(en caller:state 64 F)p:
mapped en ->lreach after_root_table en p caller ->calls_here p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach after_root_table en storage_root_allocation before /\clock caller<clock before /\heap_ptr_at before upper /\
has_word caller(strlit "root")upper /\heap_ptr_at caller(heap_next upper(n2w 32)) /\
memory caller=memory before /\memaddrs caller=memaddrs before /\be caller=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof. exact(checked_storage_digest_allocation after_root_table en caller p eq_refl eq_refl). Qed.
End Qz1320.

Module Qz1321.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz183 Qz63 Qz4b Qz162 Qz9fa Qz9f7 Qzd6c Qz186 Qz17c Qzdb Qz9fd Qz12f0 Qz67b.
Open Scope N_scope.
Lemma same_table_order_from_header {F}(s t:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->
(forall off,off=48 \/off=80 ->memory s(table_address r+n2w off)%w=memory t(table_address old+n2w off)%w) ->table_address r=table_address old ->
w2n(array_order(table_arrays_at r))+(array_capacity(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Bound & p & next & live & slots & Lay & Header & _)
(_ & _ & _ & _ & _ & _ & _ & OldBound & p' & next' & live' & slots' & OldLay & OldHeader & _) Mem Same.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(OldHeader 80 _ ltac:(right;right;left;reflexivity)))as OldCap.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Lay))))))))))as End.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 OldLay))))))))))as OldEnd.
destruct End as(_ & Cur);destruct OldEnd as(_ & Prior).
unfold gas_cell in Cap,OldCap,Cur,Prior;rewrite (Mem 48(or_introl eq_refl)),Prior in Cur;injection Cur as Ord.
rewrite (Mem 80(or_intror eq_refl)),OldCap in Cap;injection Cap as Eq.
rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);pose proof(w2n_lt top);lia).
rewrite <-Eq;rewrite <-Ord;exact OldBound.
Qed.
Lemma same_table_order_end {F}(s t:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->
memory s=memory t ->table_address r=table_address old ->
w2n(array_order(table_arrays_at r))+(array_capacity(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros R Old Mem Addr;apply(same_table_order_from_header s t hp top r old R Old);[intros;now rewrite Mem,Addr|exact Addr].
Qed.
Theorem matching_row_before_heap {F}(s t:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->
(forall off,off=48 \/off=80 ->memory s(table_address r+n2w off)%w=memory t(table_address old+n2w off)%w) ->
table_address r=table_address old ->reusable_instance_ready s top r.
Proof.
intros R Old Words Same;pose proof(same_table_order_from_header s t hp top r old R Old Words Same)as Bound.
destruct R as(Base & Width & Stride & Half & Ak & An & Ao & End & Rows);repeat first[assumption|split].
Qed.
Theorem matching_table_segments_below {F}(s t:state 64 F) hp top r old b n a:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->memory s=memory t ->
table_address r=table_address old ->instance_segments r b n ->contained_word b n a ->w2n a+8<=w2n top.
Proof.
intros Row Old Mem Same Seg Cell. pose proof(same_table_order_end s t hp top r old Row Old Mem Same)as Bound.
destruct Row as(Base & Width & Stride & Half & Ak & An & Ao & End & Rows).
assert(Ready:reusable_instance_ready s top r)by(repeat first[assumption|split]).
exact(proj2(replay_segment_interval s top r b n a Ready Seg Cell)).
Qed.
End Qz1321.

Module Qz1322.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz183 Qz63 Qz4b Qz162 Qz9fa Qz9f7 Qzd6c Qz186 Qz17c Qzdb Qz9fd Qz12f0 Qz67b.
Open Scope N_scope.
Import Qz1321 Qz12d7 Qze1d.
Lemma pair_before_output {F}(s t:state 64 F)cache roots protect dst hp row b n a:
replay_table_pair cache roots protect s ->heap_ptr_at s dst ->memory t=memory s ->
reusable_instance_ready t hp row ->(table_address row=cache \/table_address row=roots) ->
instance_segments row b n ->contained_word b n a ->w2n a+8<=w2n dst.
Proof.
intros(top & primary & secondary & H & _ & Prim & Sec & _ & _ & P & S & _) Hp Mem Row [Addr|Addr] Seg Cell;
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
- exact(matching_table_segments_below t s hp dst row primary b n a Row(proj1 P)Mem(eq_trans Addr(eq_sym Prim))Seg Cell).
- exact(matching_table_segments_below t s hp dst row secondary b n a Row(proj1 S)Mem(eq_trans Addr(eq_sym Sec))Seg Cell).
Qed.

Lemma pair_after_output {F}(s:state 64 F)cache roots (dst:word 64) hp row b n a:
w2n dst+32<=w2n cache ->w2n cache<=w2n roots ->reusable_instance_ready s hp row ->
(table_address row=cache \/table_address row=roots) ->
instance_segments row b n ->contained_word b n a ->w2n dst+32<=w2n a.
Proof.
intros Out Ord Row Addr Seg Cell;destruct(replay_segment_interval s hp row b n a Row Seg Cell)as(Low & _).
destruct Addr as[E|E];rewrite E in Low;lia.
Qed.
End Qz1322.

Module Qz1323.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12dc Qz126e Qz12c8 Qz100e Qz101c Qz101b Qz93e Qz129d Qz316 Qz17 Qze15 Qz2f9.
Import Qz4d1.
Import Qz1320 Qz1322 Qz12d7 Qz12d8 Qz9f7.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Example replay_digest_decl:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem replay_root_table_destination {F}(en gate caller:state 64 F)cache roots external protect cut p args body ls rt:
mapped en ->has_word en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
lreach replay en after_root_table gate ->lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->
Qz7e.entry_call caller(strlit "mpt_root")args body ls rt ->cut<=clock caller ->
(forall q prior,lreach after_root_table gate q prior ->cut<clock prior ->replay_table_pair cache roots protect prior) ->
exists dst,body=function_body guestFn_mpt_root /\has_word(set_locals ls(dec_clock caller))(strlit "out")dst /\
w2n dst+32<=dimword 64 /\
forall fence row b n a,reusable_instance_ready caller fence row ->(table_address row=cache \/table_address row=roots) ->
instance_segments row b n ->contained_word b n a ->
w2n a+8<=w2n dst \/w2n dst+32<=w2n a.
Proof.
intros M External ExtGap Order Begin At Here Enter Cut History.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Begin At)as Full.
pose proof(lreach_code _ _ _ _ (proj1 M)Full)as Code.
pose proof(allcalls_reach _ _ _ _ _ _ Full Here)as Shape.
change(In args [[Var Local(strlit "mpt");Var Local(strlit "root")];[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- destruct(storage_digest_after_tables gate caller p(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Begin))At Here)
as(before & upper & Path & Time & H & Out & Hp & Mem & D & Byte & Globals & Grow & Limit).
pose proof(History _ _ Path ltac:(lia))as Tables.
pose proof Tables as(top & r & peer & Old & Cap & _);unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
destruct(checked_scalar_call_argument caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w & -> & Eval & Word);change(has_word caller(strlit "root")w)in Eval;unfold has_word in Eval,Out;rewrite Out in Eval;injection Eval as <-.
exists upper;split;[reflexivity|split;[exact Word|split;[specialize(Grow Cap);pose proof(w2n_lt(heap_next upper(n2w 32)));lia|]]].
intros fence row b n a Row Addr Seg Cell;left;exact(pair_before_output before caller cache roots protect upper fence row b n a Tables H Mem Row Addr Seg Cell).
- assert(Out:has_word caller(strlit "out")external).
{ unfold has_word;rewrite(lreach_lkeep (strlit "out")replay en p caller ltac:(vm_compute;reflexivity)Full);exact External. }
destruct(checked_scalar_call_argument caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w & -> & Eval & Word);change(has_word caller(strlit "out")w)in Eval;unfold has_word in Eval,Out;rewrite Out in Eval;injection Eval as <-.
exists external;split;[reflexivity|split;[exact Word|split;[pose proof(w2n_lt cache);lia|]]].
intros fence row b n a Row Addr Seg Cell;right;exact(pair_after_output caller cache roots external fence row b n a ExtGap Order Row Addr Seg Cell).
Qed.
End Qz1323.

Module Qz1324.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz12d7 Qze1d Qz1228 Qz162 Qz4b Qz9fd Qz40a.
Open Scope N_scope.
Import Qz1323 Qz3 Qz100d Qz31f Qz130c Qz12d8 Qz12d9 Qz19d Qz7e Qz17 Qz1 Qz9f7 Qz67b Qzd6c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz12d9 Qz12da Qz1232 Qz101c Qz1a3 Qz12d8.
Import Qz183.
Local Example no_table_constructor:
allcalls(strlit "htab_copy")after_root_table=[] /\allcalls(strlit "htab_new")after_root_table=[].
Proof. vm_compute;split;reflexivity. Qed.
Lemma replay_suffix_excludes_constructors {F}(gate prior:state 64 F)q:
lreach after_root_table gate q prior ->q<>replay /\q<>after_cache_copy.
Proof.
intros P;split;intros ->.
- pose proof(allcalls_reach _ _ _ _ _ _ P (conj eq_refl eq_refl:calls_here replay(strlit "htab_copy")_))as Bad.
rewrite(proj1 no_table_constructor)in Bad;exact Bad.
- pose proof(allcalls_reach _ _ _ _ _ _ P (conj eq_refl eq_refl:calls_here after_cache_copy(strlit "htab_new")_))as Bad.
rewrite(proj2 no_table_constructor)in Bad;exact Bad.
Qed.
Import Qz12d9.
End Qz1324.

Module Qz1325.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1307.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Lemma allocator_edge_interval {F}(en caller last:state 64 F)upper hi k sh f args tail:
mapped en ->reached replay en(DecCall k sh f args tail)caller ->replay_allocators f=true ->
lchild(DecCall k sh f args tail)caller tail last ->
replay_registry_interval en upper hi caller ->replay_registry_interval en upper hi last.
Proof.
intros M At Name Edge Prior;inversion Edge;subst.
match goal with Run:evaluate(_,_)=(Some(panSem.Return _),?z), Enter:Qz7e.entry_call _ _ _ _ _ _ |- _ =>
exact(replay_allocator_keeps_registry en upper hi _ f args M Name caller _ _ _ _ z At Prior Enter Run Logic.I) end.
Qed.
Theorem replay_suffix_interval {F}(en copied gate:state 64 F)cache hi:
mapped en ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
replay_registry_interval en cache hi gate.
Proof.
intros M H Lim Copy New.
assert(Init:replay_registry_interval en cache hi en)by(split;[exists cache;exact(conj H(conj(N.le_refl _)Lim))|intros;reflexivity]).
assert(First:replay_registry_interval en cache hi copied).
{ exact(allocator_edge_interval en en copied cache hi _ _ _ _ _ M(reached_root _ _)eq_refl Copy Init). }
exact(allocator_edge_interval en copied gate cache hi _ _ _ _ _ M
(lreach_reached _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Copy))eq_refl New First).
Qed.
End Qz1325.

Module Qz1326.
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
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7e Qz19d Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d.

Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c Qz162.
Import Qz652 Qz654 Qz653 Qz50.
Import Qz655 Qz525 Qz5e0 Qz40a.
Import Qz5c6 Qz5c5 Qz562.
Import alignment.
Import Qz656 Qz657 Qz356.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.

Import Qz65e Qz65d.

Import Qz65f Qz664.
Import Qz666.
Import Qz649.
Import Qz67b.
Definition packet_room (base:word 64) bytes (a:word 64):=exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\cells(saved_arena_packet out(n2w 0)(n2w 0))a.
Lemma setter_packet_frame {F}(s t:state 64 F) tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
((root_known_empty s tab /\node_header s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
insertion_table_layout s tab keys nodes ord pos size stride cap) \/
(table_key_width size /\ready_routed_table s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->w2n base+bytes<=w2n heap ->table_outside_segment base bytes tab keys nodes ord cap stride ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,packet_room base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Fits (HT & KS & NS & OS) Run a Own.
destruct Own as(out & Low & End & Cell).
refine(separated_setter_keeps_cell s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia) Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold outside_array;
rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);unfold segment_apart in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.

Lemma two_word_packet (base hp:word 64)a:
88<=w2n base ->w2n base+16<=w2n hp ->(a=base \/a=(base+n2w 8)%w) ->packet_room base 16 a.
Proof.
intros Low Bound Cell;pose proof(w2n_lt hp)as Top.
exists(n2w(w2n base-80));assert(E:w2n(n2w(w2n base-80):word 64)=w2n base-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite E;lia|split;[rewrite E;lia|]].
destruct Cell as[->| ->];[left|right];apply w2n_11;rewrite !frame_slot_offset,E;lia.
Qed.
End Qz1326.

Module Qz1327.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzd6b Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze20 Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qz98d Qzdea Qze49.
Import Qze4c.
Import Qze50 Qze4d.
Import Qz1326.
Theorem reusable_set_packet {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->packet_room base bytes cell ->w2n base+bytes<=w2n hp ->table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qz9fd.table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,array_capacity;lia).
assert(Rdy:ready_routed_table s tab(array_keys a)(array_nodes a)(array_order a)size(Qz9fd.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(setter_packet_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qz9fd.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V (or_intror(conj Width(conj Rdy Bounds))) LowBase Top Apart Run cell Len).
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.

Definition table_cell_away hp row w:Prop:=
exists base bytes,88<=w2n base /\w2n base+bytes<=w2n(hp:word 64) /\
table_outside_segment base bytes (table_address row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(array_capacity(table_arrays_at row))(Qz9fd.table_stride row) /\
contained_word base bytes w /\packet_room base bytes w.
Theorem set_preserves_away_cell {F}(s t:state 64 F)hp row key value ret w:
reusable_instance_ready s hp row ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
table_cell_away hp row w ->memory t w=memory s w.
Proof.
intros R H L M T K V Run(b & n & Low & End & Apart & Cell & Packet).
exact(reusable_set_packet s t hp row key value ret R H L M T K V Run b n w Low Packet End Apart Cell).
Qed.
Import Qz1227.
End Qz1327.

Module Qz1328.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qze53 Qze20 Qze1d Qzd78 Qz1227 Qz67b Qz9f7 Qzd6c Qz9fd Qz40a Qz657.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1228.
Import Qz1326 Qz1327.
Lemma grow_preserves_away_cell {F}(t:state 64 F)hp stop row nodes ord w:
reusable_instance_ready t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
table_cell_away hp row w ->table_cell_away stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow (base & bytes & Low & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[lia|split;[|exact Own]]].
unfold table_outside_segment;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold segment_apart;repeat split;left;lia.
Qed.
Theorem cache_set_packet_words {F}(s t:state 64 F)hp row key value ret:
truncate_row s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n key+table_bytes row+7<=w2n(table_address row) ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r,table_address r=table_address row /\table_bytes r=table_bytes row /\
heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row t stop r /\
forall w,table_cell_away hp row w ->memory t w=memory s w /\table_cell_away stop r w.
Proof.
intros Row H Al Lim Older M T K V Run.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(setter_keeps_frontier (w2n hp)s t _ M Alloc Run Logic.I)as(top & Ptr & Grow).
destruct(public_set_older_key s t hp row key (Word value)ret Row H Al Lim Older M T K V Run)as[Same|(ns & ord & stop & P & A & New)].
- exists top,row;split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact(cache_heap_advance t hp top row Same(proj1 Grow))|]]]]].
intros w Sep;split;[exact(set_preserves_away_cell s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
destruct Sep as(b & n & Low & End & Apart & Own);exists b,n;split;[exact Low|split;[lia|exact(conj Apart Own)]].
- unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
exists top,(relocated_row row hp ns ord);split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact New|]]]]].
intros w Sep;split;[exact(set_preserves_away_cell s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
exact(grow_preserves_away_cell t hp top row ns ord w (proj1 New)(proj1 Grow)Sep).
Qed.
End Qz1328.

Module Qz1329.
Import Base Classical.
Import words.
Import panSem.
Import Qz124c Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qz1291 Qz1281 Qz1269 Qz5 Qz3 Qz19d.
Import Ast.
Import Qz1227 Qz9fd Qzd6c Qz657 Qz890 Qz1 Qz40a Qz17 Qz7e ProtectedGlobal Qz2f5 Qz2a5 Qz4b.
Import Qz12d4 Qz1328 Qz1327 Qze1d Qz126a.
Theorem cache_update_with_graph {F}(s t:state 64 F)h hp out root sec live kinds row key value ret region:
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
truncate_row s hp row ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+table_bytes row+7<=w2n(table_address row) ->
mapped s ->has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists next newrow,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\table_address newrow=table_address row /\
table_bytes newrow=table_bytes row /\truncate_row t next newrow /\witness_path_graph_at t h next out root sec live kinds /\
witness_paths t(w2n next)region live kinds /\
forall a,replay_trie_cells t h next root sec live kinds a ->table_cell_away next newrow a.
Proof.
intros Graph Paths Row Al Lim Fit M T K V Apart Run.
pose proof Graph as(H & _ & _ & _ & _ & _ & Blocks & _).
destruct(cache_set_packet_words s t hp row key value ret Row H Al Lim Fit M T K V Run)as(next & r & A & Z & Ptr & Grow & New & Kept).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Not;destruct(classic(replay_trie_cells s h hp root sec live kinds a))as[In|Off];[exact(proj1(Kept a(Apart a In)))|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch"))
by(exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds _ _ writes Graph Ptr(proj1 Grow) Hash Run Change Nodes Head Slices)as End.
exists next,r;split;[exact Ptr|split;[exact Grow|split;[exact A|split;[exact Z|split;[exact New|split;[exact End|split]]]]]].
- exact(frame_path_region s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;enough(Old:replay_trie_cells s h hp root sec live kinds a)by(exact(proj2(Kept a(Apart a Old)))).
destruct In as[Node|[Handle|(n & keyp & len & Member & Kind & P & L & Cell)]];[left;exact Node|right;left;exact Handle|right;right].
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;eapply(Nodes _);[|exact Hit];exists n;split;[exact Member|].
pose proof(proj1 Blocks n Member)as Room;destruct Kind as[Kind|Kind];rewrite Kind in Room|-*;cbn[trie_block_bytes]in Room|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists n,keyp,len;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto.
Qed.
End Qz1329.

Module Qz132a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6c Qz9fd Qz1327 Qz183 Qz67b Qz162 Qz1326 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895.
Open Scope N_scope.
Lemma table_before_region {F}(s:state 64 F)fence row b size:
reusable_instance_ready s fence row ->w2n fence<=w2n b ->
table_outside_segment b size (table_address row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(array_capacity(table_arrays_at row))(Qz9fd.table_stride row).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _) Bound.
unfold table_outside_segment,segment_apart;repeat split;right;lia.
Qed.
Theorem fresh_trie_cells_away {F}(s t:state 64 F)fence row h hp out root sec live kinds:
reusable_instance_ready s fence row ->88<=w2n fence ->w2n fence<=w2n h ->aligned 3 hp ->
witness_path_graph_at t h hp out root sec live kinds ->
(forall n,live n ->w2n fence<=w2n n) ->path_cells_above t(w2n fence)live kinds ->
forall a,replay_trie_cells t h hp root sec live kinds a ->table_cell_away hp row a.
Proof.
intros R Low Handle Al Graph Nodes Paths a Cell.
pose proof Graph as(_ & _ & End & _ & _ & _ & Blocks & _ & _ & _ & _ & Stored & _).
assert(Head:cells(trie_handle h root sec)a ->table_cell_away hp row a).
{ intros At;exists h,16;split;[lia|split;[exact End|split;[exact(table_before_region s fence row h 16 R Handle)|split]]].
- destruct At as[->| ->];unfold contained_word;[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(two_word_packet h hp a ltac:(lia) End);exact At. }
assert(Interior:forall n,live n ->w2n fence<=w2n a ->w2n a+8<=w2n hp ->table_cell_away hp row a).
{ intros n In B E;pose proof(Nodes n In);pose proof(proj1 Blocks n In);pose proof(trie_minimum_block(kinds n)).
exists fence,(w2n hp-w2n fence);assert(C:contained_word fence (w2n hp-w2n fence)a)by(unfold contained_word;lia).
split;[exact Low|split;[lia|split;[apply(table_before_region s fence row);[exact R|lia]|split;[exact C|]]]].
eapply(segment_packet _ _ _ hp Low);[lia|lia|exact C]. }
destruct Cell as[(n & In & Start & Finish)|[H|Path]];[apply(Interior n In);pose proof(Nodes n In);pose proof(proj1 Blocks n In);lia|exact(Head H)|].
destruct Path as(n & k & l & In & K & Key & Len & C).
apply(Interior n In (Paths n In K k l Key Len a C)).
destruct(Stored n In K)as(key & len & E & Fld & Slice & _).
rewrite Key in E;injection E as <-;rewrite Len in Fld;injection Fld as <-.
destruct Slice as[->|[Fit _]];[destruct C as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(nibble_cells_below k l _ a Fit(w2n_lt hp)C)as Bound.
destruct C as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(k+n2w i)%w/8*8+8<=w2n hp);change(w2n(k+n2w i)%w/8*8<w2n hp)in Bound;lia.
Qed.
End Qz132a.

Module Qz132b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzea6 Qzc66 Qzc14 Qz1d Qz7e Qz19d Qz3 Qz5 Qz1 Qz17 Qz891 Qz436 Qz5f Qz4b Qz162 Qz40a Qz2ff.

Open Scope N_scope.

Import Qz1280 Qz1262 Qz127c Qz124b Qz89f Qzc3f Qz89a Qz90e Qz909 Qz1248 Qzc3e Qz8d4.
Import Qz9ad Qz127f Qz1037.
Theorem decoder_pool_above_entry {F}(start owner en t:state 64 F) ws lo hi hash ret (fence:word 64):
heap_ptr_at en fence ->mapped en ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->registered_witness_layout start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->has_word en(strlit "db")db) ->
has_word en(strlit "root_hash")hash ->guest_arenas en ->allocated_through(w2n ws)(globals en) ->
memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->
exists top kinds live root,ret=ValWord root /\dv_pool t top live kinds /\live_child live root /\
separated_graph_paths t(w2n top)live kinds /\
w2n fence<=w2n top /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above t(w2n fence)live kinds.
Proof.
intros Fence M Low Room (Sponge & _ & _ & _ & HashRoom & db & rows & count & Cell & Extent & Registry) Range Db Hash
(hp & fp & sp & Arena & Order) Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top & Top & Fit & Cap);rewrite H in Top;injection Top as <-.
unfold heap_ptr_at in Fence;rewrite H in Fence;injection Fence as <-.
assert(Credit:allocated_through(w2n ws)(globals en))by(exists hp;auto).
destruct(decoded_witness_root_paths en t hp fp sp db hash rows count lo hi ret M Arena Order (Registry en Credit Dom Byte Keep)
ltac:(lia) ltac:(lia) (Db db Cell) Hash Run)as(bound & kinds & live & root & Result & Final & Forest & Sep & In & Extras & Paths & CA).
destruct Final as(last & Hlast & Bd & Limit).
destruct(public_decoder_heap_floor en t hp fp sp ret M Arena Order Run)as(other & Ho & Up & _).
unfold heap_ptr_at in Ho;rewrite Hlast in Ho;injection Ho as <-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(paths_floor_up t _ _ live kinds Bd Paths)|]]]].
- apply(decoded_root_dv_pool t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia) ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- split;[exact Up|split;[|exact CA]].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[trie_block_bytes]in Bad;lia|lia].
Qed.
End Qz132b.

Module Qz132c.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzea6 Qzc66 Qzc14 Qz1d Qz7e Qz19d Qz3 Qz5 Qz1 Qz17 Qz891 Qz436 Qz5f Qz4b Qz162 Qz40a Qz2ff.

Open Scope N_scope.

Import Qz1280 Qz1262 Qz127c Qz124b Qz89f Qzc3f Qz89a Qz90e Qz909 Qz1248 Qzc3e Qz8d4.
Import Qz9ad Qz127f Qz1037.
Import extra.
Import Qz12a5 Qz12a6 Qz8c0 Qz63 Qz191 Qz1a3 Qz50 Qz1a2.
Local Opaque evaluate guest_table.
Import Qz132b Qz12a7 Qz89c.
Theorem registered_handle_above_entry {F}(start owner s t:state 64 F)ws lo hi hash sec ret (fence:word 64):
heap_ptr_at s fence ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_mpt_from_witness)s ->
has_word s(strlit "secured")sec ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->
registered_witness_layout start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->has_word s(strlit "db")db) ->has_word s(strlit "root_hash")hash ->
guest_arenas s ->allocated_through(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->
evaluate(function_body guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at t h(heap_next h(n2w 16))out root sec live kinds /\separated_graph_paths t(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above t(w2n fence)live kinds.
Proof.
intros Fence M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Run & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ s) E) as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & last2 & A2 & L2 & First & R2 & Second & _).
rewrite Args in A2;injection A2 as <-;rewrite Look in L2;injection L2 as <- <- <-;rewrite Run in R2;injection R2 as <- <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
assert(Operands:forall db hash,has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
has_word (set_locals ls(dec_clock s))(strlit "db")db /\
has_word (set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold has_word;cbn[set_locals locals];rewrite <-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_ & _ & _ & _ & _ & db & rows & count & Cell & _).
destruct(Operands db hash (Db db Cell) Hash)as(DbEn & HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->has_word(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as <-;exact DbEn. }
destruct(decoder_pool_above_entry start owner (set_locals ls(dec_clock s)) z ws lo hi hash val fence Fence
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At First)) Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)
as(h & kinds & live & root & -> & Pool & Child & Paths & Up & Nodes & Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en) in * end.
pose proof(reached_trans _ _ _ _ _ _ At Second)as CallerAt.
pose proof(path_code _ _ (proj1 M) _ _ CallerAt) as Cc.
destruct(ProofBatch0064.Qz12a7.tail_result_frame _ _ _ _ _ Tail) as(body & pars & shape & end_ & Enter & Make & Same).
assert(New:reached Qz1d.entry_call start body(set_locals pars(dec_clock caller))) by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us & A & L & _);cbn [OPT_MMAP eval] in A;unfold caller in A;cbn [set_var set_locals locals] in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "root_node")root) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:has_word entry(strlit "secured")sec) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_allocation_workspace start entry (function_body guestFn_mpt_new) M B eq_refl New)as(out & Installed & HashOut & base & Hbase & Work & Limit).
assert(H:heap_ptr_at entry h)by(exact(proj1 Pool)).
unfold heap_ptr_at in H;rewrite H in Hbase;injection Hbase as <-.
assert(Small:key_workspace_end out<=w2n fence).
{ destruct Registry as(Sp & _ & _ & _ & HashRoom & _);destruct Alloc as(top & Pt & Floor & _);unfold heap_ptr_at in Fence;rewrite Fence in Pt;injection Pt as <-;unfold key_workspace_end;pose proof(HashRoom out Installed);lia. }
assert(Above:forall n,live n ->key_workspace_end out<=w2n n)by(intros n N';pose proof(Nodes n N');lia).
pose proof(cells_above_lower z _ _ live kinds Small Keys)as Cells.
destruct(publish_decoded_paths_before_handle entry end_ h out root sec ret live kinds (path_mapped _ _ _ _ M New) H Limit HashOut Work
N S Pool Child Above Paths Cells Make)as(Value & Graph & PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
destruct(mpt_new_publishes_root entry end_ h root sec ret Cc H Limit N S Make)as((_ & _ & _ & _ & KeepOld) & _).
assert(After:path_cells_above end_ (w2n fence)live kinds).
{ exact(old_cells_survive entry end_ h _ live kinds kinds Keys (proj1(proj2 Pool))(fun a Fit=>KeepOld a ltac:(left;lia))(fun _ _=>eq_refl)). }
change(witness_path_graph_at(state_frame last)h(heap_next h(n2w 16))out root sec live kinds /\separated_graph_paths(state_frame last)(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above(state_frame last)(w2n fence)live kinds);rewrite Same;exact(conj Graph(conj PathsBelow(conj Up(conj Nodes After)))).
Qed.
End Qz132c.

Module Qz132d.
Import Qz90e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz441 Qz3 Qz8c1 Qz2f4 Qz436 Qz797 Qz45b Qz891 Qz43a Qz17 Qz944 Qzc14 Qz2ff Qz60f Qz62f Qz43c Qz945 Qzc66 Qz63b Qz31f Qz7e Qz461 Qz40a Qz12a0 Qzea6 Qz12a3 Qz1235 Qz5f2 Qz1a3 Qz5 Qz89f Qz1d Qz434 Qz162 Qz1a2 Qz5f Qz4b.

Open Scope N_scope.

Local Abbreviation replay := (function_body guestFn_compute_state_root).
Local Abbreviation make_handle := (function_body guestFn_mpt_from_witness).
Import Qz12a4 Qz12a7 Qz124b.
Import Qz909.
Import Qz132c Qz908.
Theorem reached_replay_constructor_frontier {F}(start en caller last:state 64 F)
site args body ls rt ret ws hp lo hi lower (fence:word 64):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi caller ->heap_ptr_at caller fence ->
reached replay en site caller ->lower<=clock caller ->
calls_here site(strlit "mpt_from_witness")args ->
Qz7e.entry_call caller(strlit "mpt_from_witness")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at last h(heap_next h(n2w 16))out root(n2w 1)live kinds /\separated_graph_paths last(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above last(w2n fence)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Interval Fence At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp & _ & _ & _ & HashRoom & db & arr & count & Cell & Extent & Protected).
destruct(state_root_replay_entry_operands en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> & Entered & DB & Sec & hash & Hash).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Caller.
destruct(ProofBatch0064.Qz12a4.reached_witness_constructor_arenas start caller site args lower Map Base Standalone Saved Caller Low Here)
as(top & fp & sp & Pointers & Arena).
assert(Alloc:allocated_through(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct Interval as(Live & Keep).
destruct Live as(actual & H & Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as <-.
set(z:=set_locals ls(dec_clock caller))in *.
assert(Live:allocated_through(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(registered_handle_above_entry start en z last ws lo hi hash (n2w 1) ret fence Fence Map Base
(reached_trans _ _ _ _ _ _ Visit Entered) Sec Floor Room Layout Hi _ Hash (ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena)))) Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as <-;exact DB.
Qed.
End Qz132d.

Module Qz132e.
Import Qz89f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz132a Qz132d Qz12a4 Qz12a0 Qzea6 Qz131e Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qz12f0 Qz1228 Qz1a2.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem constructor_separates_replay_tables {F}(start en s t:state 64 F)(fence:word 64) site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi s ->
heap_ptr_at s fence ->reached replay en site s ->calls_here site(strlit "mpt_from_witness")args ->
Qz7e.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at t h(heap_next h(n2w 16))out root(n2w 1)live kinds /\
witness_paths t(w2n(heap_next h(n2w 16)))(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
(forall n,live n ->w2n fence<=w2n n) /\
forall row,truncate_row s fence row ->truncate_row t(heap_next h(n2w 16))row /\
forall a,replay_trie_cells t h(heap_next h(n2w 16))root(n2w 1)live kinds a ->table_cell_away(heap_next h(n2w 16))row a.
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
Ptr At Here Enter Run.
destruct(reached_replay_constructor_frontier start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & Rise & Nodes & Slice).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Hash|split;[exact Graph|]]].
pose proof(reached_trans _ _ _ _ _ _ Outer At)as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qz12a4.reached_witness_constructor_arenas start s site args 0 M B P S Actual(N.le_0_l _)Here)as(old & fp & sp & Arena & Ord).
unfold heap_ptr_at in Ptr;rewrite(proj1 Arena)in Ptr;injection Ptr as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qz12a4.witness_constructor_decl)Lookup)as ->.
destruct(returning_replay_preserves_older_words(set_locals ls(dec_clock s))t old fp sp ret Ms Arena Ord Run)as((top & End & Up & Limit) & Equal).
pose proof Graph as(Gp & _ & Hroom & _ & _ & _ & _ & _ & _ & _ & _ & _ & Above).
unfold heap_ptr_at in Gp;rewrite Gp in End;injection End as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
- exact(protect_decoded_region t (heap_next h(n2w 16)) h(key_workspace_end out)(w2n h+16)live kinds ltac:(lia)Paths Above).
- split;[exact Nodes|]. intros row Row.
assert(Old:truncate_row t old row).
{ apply(truncate_row_segments s t old row Row D Byte).
intros base bytes addr Seg Cell;destruct(reusable_table_contents_segments s old _ _ _ _ (proj2(proj2(proj2(proj1 Row))))(proj1(proj1 Row))(proj1(proj2(proj2(proj1 Row)))) base bytes Seg)as(Low & Len & Extent).
apply Equal;unfold contained_word in Cell;lia. }
split;[exact(cache_heap_advance _ old _ _ Old Up)|].
destruct(proj1 Interval)as(bound & Ph & Raised & _);rewrite(proj1 Arena)in Ph;injection Ph as <-.
apply(fresh_trie_cells_away t t old row h (heap_next h(n2w 16))out root(n2w 1)live kinds(proj1 Old)
ltac:(change(w2n sponge_frontier)with 2701132496 in Space;lia) Rise(aligned_align _ _) Graph Nodes Slice).
Qed.
End Qz132e.

Module Qz132f.
Import Qz89f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz132a Qz132d Qz12a4 Qz12a0 Qzea6 Qz131e Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qz12f0 Qz1228 Qz1a2.
Import Qz132e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition owned_cache_graph {F}(s:state 64 F)cache h out sec region:Prop:=
exists hp row root live kinds,table_address row=cache /\table_bytes row=20 /\truncate_row s hp row /\
witness_path_graph_at s h hp out root sec live kinds /\witness_paths s(w2n hp)region live kinds /\
forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a.
Theorem constructor_opens_cache_graph {F}(start en s t:state 64 F)cache roots protect site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi s ->
replay_table_pair cache roots protect s ->reached replay en site s ->calls_here site(strlit "mpt_from_witness")args ->
Qz7e.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
owned_cache_graph t cache h out(n2w 1)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence & row & peer & Ptr & Bound & A & _ & Z & _ & Row & _) At Here Enter Run.
destruct(constructor_separates_replay_tables start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & _ & Rows).
destruct(Rows row Row)as(New & Away).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(heap_next h(n2w 16)),row,root,live,kinds;exact(conj A(conj Z(conj New(conj Graph(conj Paths Away))))).
Qed.
End Qz132f.

Module Qz1330.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1329 Qz132f Qz12d4 Qz1327 Qz126a Qz1228 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f.
Import Classical.
Import Qz8d4.
Local Opaque evaluate.
Lemma same_graph_cells {F}(s t:state 64 F)h hp top root sec live kinds:
trie_blocks(w2n hp)live kinds ->
(forall a,cells(witness_memory h hp kinds live)a ->memory t a=memory s a) ->
forall a,replay_trie_cells t h top root sec live kinds a ->replay_trie_cells s h hp root sec live kinds a.
Proof.
intros Blocks Same a[N|[Hdr|(n & key & len & In & K & P & L & C)]];[left;exact N|right;left;exact Hdr|right;right].
assert(Fields:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Same;exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Bound.
destruct K as[E|E];rewrite E in Bound|-*;cbn[trie_block_bytes]in Bound|-*;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Fields 32(or_introl eq_refl))in P;rewrite(Fields 40(or_intror eq_refl))in L;exists n,key,len;auto.
Qed.
Lemma away_cell_later hp next row a:w2n(hp:word 64)<=w2n(next:word 64) ->
table_cell_away hp row a ->table_cell_away next row a.
Proof. intros Rise(b & n & Low & End & Rest);exists b,n;split;[exact Low|split;[lia|exact Rest]]. Qed.
Theorem joint_replay_frame {F}(s t:state 64 F)cache h hp next out root sec row live kinds region p res:
table_address row=cache ->table_bytes row=20 ->truncate_row s hp row ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall b n a,instance_segments row b n ->contained_word b n a ->memory t a=memory s a) ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->memory t a=memory s a) ->
owned_cache_graph t cache h out sec region.
Proof.
intros A Size Row G Paths Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Not;destruct(classic(replay_trie_cells s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists next,row,root,live,kinds;split;[exact A|split;[exact Size|split;[exact(replay_cache_segment_frame s t hp row next Row Grow D Byte Tables)|split;[exact End|split]]]].
- exact(frame_path_region s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;apply(away_cell_later hp next row a Grow),Apart.
exact(same_graph_cells s t h hp next root sec live kinds Blocks (fun a N=>Words a(or_introl N)) a In).
Qed.
End Qz1330.

Module Qz1331.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1330 Qz132f Qz12d4 Qz1327 Qz12f0 Qz12c4 Qz12d3 Qz12d2 Qz12be Qzea6 Qzbff Qz97e Qz2f0 Qz5f2 Qz60f Qz436 Qz891 Qz1ad Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f Qz12c6 Qz890 Qz2a5 Qz2f5 ProtectedGlobal.
Lemma graph_word_range {F}(s:state 64 F)h hp out root sec live kinds a:
witness_path_graph_at s h hp out root sec live kinds ->aligned 3 hp ->replay_trie_cells s h hp root sec live kinds a ->
key_workspace_end out<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(_ & _ & Room & Low & High & _ & Blocks & _ & _ & _ & _ & Stored & Above) Al [(n & In & L & R)|[Hdr|(n & key & len & In & K & P & L & Cell)]].
- specialize(High n In);pose proof(proj1 Blocks n In);lia.
- destruct Hdr as[->| ->];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split;[exact(Above n In K key len P L a Cell)|].
destruct(Stored n In K)as(k & l & P' & L' & Sl & _);rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(nibble_cells_below key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia.
Qed.
Theorem optional_joint_cache_graph {F}(start s t:state 64 F)cache h out sec region ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start optional_account_body s ->w2n sponge_frontier<=w2n cache ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
owned_cache_graph s cache h out sec region ->evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->
owned_cache_graph t cache h out sec region.
Proof.
intros M B Constants P S At Floor Scratch(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart) Run.
destruct(optional_entry_heap start s M B At)as(old & Ptr & _ & Lim & Al).
pose proof(proj1 G)as H;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(key_workspace_end out)).
assert(Sp:w2n sponge_frontier<=lo)by(unfold lo,key_workspace_end;lia).
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(optional_scratch_order start s M B At out (proj1(proj2 G)) p Found);pose proof(Scratch p Found);unfold lo,key_workspace_end;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_ & _ & Room & Low & _);unfold lo;lia).
destruct(scoped_optional_account_frame_on_return true start s t hp lo 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top & Last & Grow & _) & Words).
eapply(joint_replay_frame s t cache h hp top out root sec row live kinds region optional_account_body _ Addr Size Row G Paths Apart Last Grow);
[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(optional_account_body,s)(path_code _ _ (proj1 M) _ _ At)eq_refl _ _ Run)|exact Run| |].
- intros b n a Seg Cell;destruct(replay_segment_interval s hp row b n a(proj1 Row)Seg Cell);apply Words;unfold lo;try rewrite <-Addr;lia.
- intros a In;destruct(graph_word_range s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End Qz1331.

Module Qz1332.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1329 Qz1330 Qz1331 Qz132f Qz12d4 Qz1327 Qz126a Qz1228 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f Qz5e3 Qz43b Qz43c Qz101c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Lemma owned_cache_graph_frame {F}(s t:state 64 F)cache h out sec region:
state_frame t=state_frame s ->owned_cache_graph s cache h out sec region ->owned_cache_graph t cache h out sec region.
Proof.
intros Frame(hp & row & root & live & kinds & A & Z & Row & G & Paths & P).
exists hp,row,root,live,kinds;split;[exact A|split;[exact Z|split;[exact(truncate_row_frame s t hp row Frame Row)|]]].
change(witness_path_graph_at(state_frame t)h hp out root sec live kinds /\witness_paths(state_frame t)(w2n hp)region live kinds /\
forall a,replay_trie_cells(state_frame t)h hp root sec live kinds a ->table_cell_away hp row a).
rewrite Frame;exact(conj G(conj Paths P)).
Qed.
Theorem account_cache_joint_update {F}(start en caller t:state 64 F)cache h out sec region pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en account_table_site caller ->has_word caller(strlit "cache")cache ->replay_item_inputs en cache ->
owned_cache_graph caller cache h out sec region ->
Qz7e.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->owned_cache_graph t cache h out sec region.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0064.Qz12d5.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller account_table_site M B eq_refl Site)as(top & Ptr & _ & Lim & Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in *.
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Ms)Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(tab & -> & E & T).
change(has_word caller(strlit "cache")tab)in E;unfold has_word in E,Tab;rewrite Tab in E;injection E as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 1%nat _ _ (proj1 Ms)Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ (proj1 Ms)Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(value & _ & _ & V).
pose proof(account_cache_item_key en caller cache key(path_mapped _ _ _ _ M Outer)At Ev(fun x Site=>Items _ x(or_introl eq_refl)Site))as Fit.
set(z:=set_locals ls(dec_clock caller))in *.
destruct(owned_cache_graph_frame caller z cache h out sec region eq_refl Prior)as(hp & row & root & live & kinds & A & Sz & R & G & Paths & Apart).
pose proof(proj1 G)as H;change(heap_ptr_at caller hp)in H;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(cache_update_with_graph z t h hp out root sec live kinds row key value ret region G Paths R Al Lim ltac:(rewrite Sz,A;exact Fit)
Ms ltac:(rewrite A;exact T) K V Apart Run)as(next & r & Ht & Grow & Addr & Size & New & Graph & Zone & Sep).
exists next,r,root,live,kinds;split;[congruence|split;[congruence|exact(conj New(conj Graph(conj Zone Sep)))]].
Qed.
End Qz1332.

Module Qz1333.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1292 Qz100e Qz101c Qz60.
Local Definition reset_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition account_cache_loop:=match account_tail with Seq _ (Seq loop _)=>loop|_=>Skip end.
Local Definition after_cache_loop:=match account_tail with Seq _ (Seq _ later)=>later|_=>Skip end.
Local Example tail_shape:account_tail=Seq reset_index(Seq account_cache_loop after_cache_loop) /\
List.filter ProofBatch0064.Qz12d5.cache_write(subs after_cache_loop)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem account_cache_loop_origin {F}(en caller:state 64 F):
lreach account_tail en account_table_site caller ->
exists u,state_frame u=state_frame en /\lreach account_tail en account_cache_loop u /\lreach account_cache_loop u account_table_site caller.
Proof.
intros Path;rewrite(proj1 tail_shape)in Path|-*.
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad & _)|[Bad|(u & Assign & Inside)]];[discriminate Bad| |].
{ pose proof(lreach_first _ _ _ _ Bad)as[(E & _)|(child & st & Edge & Tail)];[discriminate E|inversion Edge]. }
destruct(lreach_seq _ _ _ _ _ Inside)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- exists u;split;[destruct(assignment_state _ _ _ _ Assign)as(w & _ & ->);reflexivity|split;[|exact Loop]].
eapply lrs;[eapply lrs;[apply lr0|exact(l_seqr _ _ _ _ Assign)]|apply l_seql].
- assert(In:List.In account_table_site(List.filter ProofBatch0064.Qz12d5.cache_write(subs after_cache_loop)))
by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Tail)|reflexivity]).
rewrite(proj2 tail_shape)in In;contradiction.
Qed.
End Qz1333.

Module Qz1334.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzfb8 Qz1332 Qz1331 Qz132f Qz1333 Qz1292 Qz126d Qz1293 Qz12d5 Qz101c Qz60 Qzca Qz97e Qz2f0 Qz5f2 Qz60f Qz436 Qz891 Qzbff Qz12be Qz1a2 Qz12c7 Qz100e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>account_alloc p||ProofBatch0064.Qz12d5.cache_write p end.
Local Definition bound f:=replay_readers f||bool_decide(f=strlit "ws_get_account_optional").
Local Example loop_check:normal_region_check leaf bound account_cache_loop=true /\
List.filter ProofBatch0064.Qz12d5.cache_write(subs account_cache_loop)=[account_table_site] /\
forallb(fun p=>negb(leaf p)||match p with While _ _=>false|_=>forallb(fun x=>negb(ProofBatch0064.Qz12d5.cache_write x))(List.tl(subs p))end)(subs account_cache_loop)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem joint_cache_before_set {F}(start en u caller:state 64 F)cache h out sec region:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->lreach replay en account_cache_loop u ->has_word u(strlit "cache")cache ->
w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
replay_item_inputs en cache ->owned_cache_graph u cache h out sec region ->
(forall p,account_alloc p=true ->normal_region_phrase account_cache_loop u(fun s=>owned_cache_graph s cache h out sec region)p) ->
lreach account_cache_loop u account_table_site caller ->owned_cache_graph caller cache h out sec region.
Proof.
intros M B Constants P S En Loop Cache Floor Nib Items Init Block Site.
set(Own:=fun s:state 64 F=>owned_cache_graph s cache h out sec region).
assert(Same:forall s t,state_frame t=state_frame s ->Own s ->Own t)by(intros;apply(owned_cache_graph_frame s t);assumption).
assert(Atom:forall p,leaf p=true ->normal_region_phrase account_cache_loop u Own p).
{ intros p Mark;destruct(account_alloc p)eqn:Alloc;[exact(Block p Alloc)|].
intros s t At Prior Run;destruct(ProofBatch0064.Qz12d5.cache_write p)eqn:Write.
- assert(In:List.In p(List.filter ProofBatch0064.Qz12d5.cache_write(subs account_cache_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Write]).
rewrite(proj1(proj2 loop_check))in In;destruct In as[<-|[]].
destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & last & Enter & Body & ->).
assert(C:has_word s(strlit "cache")cache)by(unfold has_word;rewrite(lreach_lkeep (strlit "cache") account_cache_loop u account_table_site s ltac:(vm_compute;reflexivity)At);exact Cache).
apply(Same last);[reflexivity|exact(account_cache_joint_update start en s last cache h out sec region pc ls rt ret M B En
(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Loop At) C Items Prior Enter Body)].
- destruct p;cbn[leaf]in Mark;try solve[rewrite Alloc,Write in Mark;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Prior.
+ destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);apply(Same s);[reflexivity|exact Prior]. }
assert(Bind:forall key sh f args tail (s t:state 64 F),bound f=true ->lreach account_cache_loop u(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail t ->Own s ->Own t).
{ intros key sh f args tail s t Name At Edge Prior;inversion Edge;subst.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Route))as Actual.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C.
match goal with E:Qz7e.entry_call s f args ?pc ?ls ?rt |- _=>pose proof(entry_reached _ _ _ _ _ _ _ _ _ Actual(conj eq_refl eq_refl)E)as Visit;destruct E as(vs & _ & Lookup & _)end.
unfold bound in Name;apply orb_true_iff in Name as[Read|Name].
- rewrite C in Lookup;match goal with R:evaluate(?p,set_locals ?ls(dec_clock s))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qz123a.replay_readers_sound f Read vs p ls _ Lookup (set_locals ls(dec_clock s))z _ C R)as Eq end.
apply(Same s);[exact Eq|exact Prior].
- apply bool_decide_spec in Name;subst f;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qz12be.storage_frame_decls)Lookup)as ->.
match goal with R:evaluate(_,?st)=(Some(panSem.Return ?ret),?z) |- _=>apply(Same z);[reflexivity|exact(optional_joint_cache_graph start st z cache h out sec region ret M B Constants P S Visit Floor Nib (Same s st eq_refl Prior) R)]end. }
destruct(normal_region_at_site account_cache_loop u Own leaf bound Same Atom Bind account_table_site caller(proj1 loop_check)Init Site)
as[(_ & Done)|(p & s & Leaf & Reach & Prior & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & t & Edge & Route)];[exact Prior|].
pose proof(proj1(forallb_forall _ _)(proj2(proj2 loop_check))p(lreach_sub _ _ _ _ Reach))as Clear.
cbn beta in Clear;rewrite Leaf in Clear;cbn[negb orb]in Clear.
pose proof(lreach_sub _ _ _ _ Route)as In;exfalso;destruct Edge;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In account_table_site xs)end;
try solve[cbn[subs List.tl];exact In|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in In;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear account_table_site Incl)as Bad;discriminate Bad.
Qed.
End Qz1334.

Module Qz1335.
Import Base Classical.
Import words.
Import panSem.
Import Qz124c Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qz1291 Qz1281 Qz1269 Qz5 Qz3 Qz19d.
Import Ast.
Import Qz1227 Qz9fd Qzd6c Qz657 Qz890 Qz1 Qz40a Qz17 Qz7e ProtectedGlobal Qz2f5 Qz2a5 Qz4b.
Import Qz12d4 Qz1327.
Theorem cache_set_graph_from_packets {F}(s t:state 64 F)h hp out root sec live kinds row key value ret:
witness_path_graph_at s h hp out root sec live kinds ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
mapped s ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp row ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->account_loop_graph t h out sec.
Proof.
intros Graph Paths M Lim Ready T KeyArg V Apart Run.
pose proof(proj1 Graph)as Hp;pose proof Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact Hp|lia]).
destruct(setter_keeps_frontier (w2n hp)s t _ M Alloc Run Logic.I)as(next & Next & Rise & _).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Off;apply(set_preserves_away_cell s t hp row key value ret a Ready Hp Lim M T KeyArg V Run),Apart.
destruct(classic(replay_trie_cells s h hp root sec live kinds a));[assumption|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch")).
{ exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run). }
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds (function_body guestFn_htab_set) (Some(panSem.Return ret)) writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _);exact E|]].
intros n In K digits len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes (n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K digits len P L a Cell).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12a9 Qz1293 Qz1292 Qz1291 Qz126f Qz126d Qz12b8 Qz162 Qz129e Qz129c Qz129b Qz12aa Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz869 Qzfb8 Qz3a3.
Import Qz12bd Qz12be Qzca Qz6d3 Qz1a2 Qzbff Qz50.
Import Qz12bf Qz12c3 Qz12d3 Qz12d4 Qzd78 Qzd6c Qz1227 Qz9fd Qz1250 Qz97e Qz2f0 Qz2ff Qz5e3 Qz43b Qz43c Qz434 Qz2f4.
Open Scope N_scope.
Import Qz12d5.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_account_packets {F}(start:state 64 F):Prop:=forall en s caller h out,
reached Qz1d.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
lreach account_tail s account_table_site caller ->account_loop_graph caller h out(n2w 1) ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\
forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Theorem account_frames_from_packets {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
checked_live_saved_pairs start ->replay_account_packets start ->account_loop_frames start.
Proof.
intros M B Constants P S Sites Rows en s h out Outer Visit H.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Visit))as Tail.
refine(account_replay_writers start en s h out(n2w 1) M B Sites Outer Visit H _ _).
2:{ intros u t ret At Run Own;exact(optional_account_graph_on_return start u t h out(n2w 1)ret M B Constants P S
(reached_trans _ _ _ _ _ _ Tail At)Own Run). }
intros caller t At Own Run;destruct(Rows en s caller h out Outer Visit H At Own)as(hp & root & live & kinds & row & Tab & Graph & Paths & Ready & Apart).
pose proof(reached_trans _ _ _ _ _ _ Tail(lreach_reached _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as MC.
destruct ProofBatch0064.Qz12d5.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller account_table_site M B eq_refl Site)as(old & Ptr & _ & Lim & _).
pose proof(proj1 Graph)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
let args:=eval hnf in account_table_site in lazymatch args with Call _ _ ?xs=>set(av:=xs)end.
destruct(checked_scalar_call_argument caller _ av body ls rt _ _ _ 0%nat _ _ (proj1 MC) Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)
as(tab & -> & Addr & T).
change(FLOOKUP(locals caller)(strlit "cache")=Some(ValWord tab))in Addr;rewrite Tab in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument caller _ av _ ls rt _ _ _ 1%nat _ _ (proj1 MC) Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(key & _ & _ & K).
destruct(checked_scalar_call_argument caller _ av _ ls rt _ _ _ 2%nat _ _ (proj1 MC) Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(value & _ & _ & V).
set(entry:=set_locals ls(dec_clock caller)).
assert(Row:reusable_instance_ready entry hp row).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame caller entry hp hp _ _ _ (table_lanes row) _ Content (N.le_refl _) Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
exact(cache_set_graph_from_packets (set_locals ls(dec_clock caller))last h hp out root(n2w 1)live kinds row key value ret Graph Paths MC Lim Row T K V Apart Exec).
Qed.
End Qz1335.

Module Qz1336.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz93e Qz97e Qz2f0 Qz89f Qz1334 Qz1332 Qz132f Qz1333 Qz1293 Qz1292 Qz1335 Qz126d Qz101c Qz5f2 Qz60f Qz436 Qz891 Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qze1d Qz1a2.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem cache_packet_at_loop_site {F}(start en s caller:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "cache")cache ->
w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
replay_item_inputs en cache ->owned_cache_graph s cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)) ->
(forall u,lreach account_tail s account_cache_loop u ->forall p,account_alloc p=true ->
normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)))p) ->
lreach account_tail s account_table_site caller ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root sec live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\
forall a,replay_trie_cells caller h hp root sec live kinds a ->table_cell_away hp row a.
Proof.
intros M B Constants P S En Tail Cache Floor Nib Items Init Block Site.
destruct(account_cache_loop_origin s caller Site)as(u & Frame & Loop & At).
assert(Keep:keeps_local(strlit "cache")account_tail && nobind(strlit "cache")account_tail=true)by(vm_compute;reflexivity).
assert(C:has_word u(strlit "cache")cache)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Keep Loop);exact Cache).
destruct(joint_cache_before_set start en u caller cache h out sec _ M B Constants P S En
(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Tail Loop)C Floor Nib Items
(owned_cache_graph_frame s u _ _ _ _ _ Frame Init)(Block u Loop)At)as(hp & row & root & live & kinds & Addr & Size & Row & Graph & Paths & Apart).
exists hp,root,live,kinds,row;split;[rewrite Addr;unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Keep Site);exact Cache|exact(conj Graph(conj Paths(conj(proj1 Row)Apart)))].
Qed.
End Qz1336.

Module Qz1337.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz1331 Qz1330 Qz128a Qz1270 Qz89f.
Theorem insertion_cache_cells {F}(s t:state 64 F)h hp next out root r sec live kinds more ks row fence:
reusable_instance_ready s fence row ->88<=w2n fence ->w2n fence<=w2n hp ->w2n fence+24<=w2n next ->
aligned 3 next ->witness_path_graph_at t h next out r sec more ks ->
ins_grown hp live kinds next more ks ->replay_path_origins s t hp live kinds more ks ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
forall a,replay_trie_cells t h next r sec more ks a ->table_cell_away next row a.
Proof.
intros Ready Low Old Room Al G (Rise & Stay & Born) Paths Prior a At.
pose proof(graph_word_range t h next out r sec more ks a G Al At)as(_ & End).
assert(Fresh:w2n hp<=w2n a ->table_cell_away next row a).
{ intros Floor;exists fence,(w2n next-w2n fence).
assert(C:contained_word fence (w2n next-w2n fence)a)by(unfold contained_word;lia).
split;[exact Low|split;[lia|split;[apply(table_before_region s fence row);[exact Ready|lia]|split;[exact C|]]]].
eapply(segment_packet _ _ _ next Low);[lia|lia|exact C]. }
assert(FromOld:replay_trie_cells s h hp root sec live kinds a ->table_cell_away next row a)by(intro It;exact(away_cell_later hp next row a Rise(Prior a It))).
destruct At as[(n & In & Left & Right)|[Head|Path]].
- destruct(Born n In)as[Was|Above];[apply FromOld;left;exists n;destruct(Stay n Was)as(_ & Eq);rewrite Eq in Right;auto|apply Fresh;lia].
- apply FromOld;right;left;exact Head.
- destruct(Paths a Path)as[Was|New];[apply FromOld;right;right;exact Was|exact(Fresh New)].
Qed.
End Qz1337.

Module Qz1338.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qz124b Qz1282 Qz1269 Qz128a Qz128c Qz124a Qz7e Qz19d Qz1d Qz17 Qz89e Qz886 Qz4be Qz1 Qz5 Qz3 Qz89f Qz908 Qz90c Qz8d2 Qz8d3 Qz191 Qz63 Qz2a0 Qz49 Qz3c Qz1266 Qz308 Qz31f Qz8a1 Qz4bf Qz61 Qz89c Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8ce Qz126a Qz1270 Qz124c Qz1249 Qz39b Qz89c.
Theorem positive_setter_path_origins {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\replay_path_origins s t hp live kinds more ks.
Proof.
intros M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=InheritedOrFresh (w2n hp)(fun x=>witness_path_cells s live kinds(n2w x))).
assert(Origin:witness_paths s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(protected_key_binding start s en h hp out root sec live kinds vp vn region M B At H Graph Val Origin Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
assert(Locs:has_word en(strlit "vptr")vp /\has_word en(strlit "vlen")vn).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")vp /\has_word caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_false _ _ _ _ G)in Step.
destruct(witness_insert_set_region start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
assert(Zone:witness_paths before(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Above].
- rewrite n2w_w2n in Was;destruct Was as(oldnode & oldkey & oldlen & WA & WK & WP & WL & WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply path_allowed_fresh;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(publish_updated_region before endstate h next out r sec more ks ret end_ Hret Rret Pool Zone Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]]|].
destruct Pool as(_ & _ & _ & _ & _ & Apart & Blocks & _).
destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
assert(Change:writes_within(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:disjoint_cells(cells(witness_memory h next ks more))(fun a=>a=h)).
{ intros a(n & In & Lower & Upper) ->;destruct(Apart n In);lia. }
pose proof(frame_path_region before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n & k & l & In & K & Pk & Ln & Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right].
Qed.
End Qz1338.

Module Qz1339.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1336 Qz1337 Qz1338 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f.
Lemma cache_segment_excludes_packet hp row w base bytes:
table_cell_away hp row w ->instance_segments row base bytes ->contained_word base bytes w ->False.
Proof.
intros(b & n & Low & End & (Header & Keys & Nodes & Ord) & C & _) Seg In.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold contained_word,segment_apart in *;lia.
Qed.

Import Qz8d4.
Lemma cache_segment_outside_live {F}(s:state 64 F)h hp root sec live kinds row base bytes w:
trie_blocks(w2n hp)live kinds ->
(forall x,replay_trie_cells s h hp root sec live kinds x ->table_cell_away hp row x) ->
instance_segments row base bytes ->contained_word base bytes w ->~live_node_cell live kinds w.
Proof.
intros(Fits & _) Away Seg Word (node & Inside & Bounds).
pose proof(Fits node Inside)as Top.
set(stop:=w2n node+trie_block_bytes(kinds node)).
assert(Size:8<=trie_block_bytes(kinds node))by(destruct(kinds node);cbn;lia).
set(pos:=N.min(w2n w)(stop-8)).
assert(At:w2n(n2w pos:word 64)=pos)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold pos;pose proof(w2n_lt w);lia]).
assert(G:replay_trie_cells s h hp root sec live kinds(n2w pos)).
{ left;exists node;split;[exact Inside|];rewrite At;unfold pos,stop;lia. }
destruct(Away _ G)as(b & n & Low & End & (Header & Keys & Nodes & Ord) & C & _).
unfold contained_word in Word,C;rewrite At in C;unfold pos,stop in C.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold segment_apart in *;unfold array_capacity in *;lia.
Qed.
End Qz1339.

Module Qz133a.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz72 Qz356 Qz40a Qz357.
Import Qz657 Qz2a5 ProtectedGlobal Qz2f5 Qz17.
Import finite_map.
Definition mpt_heap_helpers:=List.map strlit ["memzero";"memcpy";"mpt_fail";"node_invalidate";"memeq";"min";"common_prefix_length";"node_new_leaf";"node_new_ext";"node_new_branch";"_create_branch_from_two_leaves";"_insert_into_leaf";"_split_extension";"_mpt_insert_node"].
Definition mpt_heap_table:=fold_left add_arena_routine mpt_heap_helpers allocator_only.
Import Qz8d3.
Example mpt_heap_checked:arena_check mpt_heap_table insert_set_call=true.
Proof. vm_compute;reflexivity. Qed.
Theorem insert_preserves_alignment {F}:@credit_effect aligned_heap_global F insert_set_call.
Proof.
refine(credit_check_sound _ unrelated_heap_alignment _ _ _ mpt_heap_checked).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F)mpt_heap_helpers allocator_only allocator_aligned_heap).
Qed.
End Qz133a.

Module Qz133b.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz309 Qz30a Qz96 Qz778 Qz8d9 Qz933 Qz82e Qz30c Qz909 Qz908 Qz8d5.
Import Qz1283 Qz1284 Qz1269 Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz2ff Qz36c Qz64 Qz1268 Qz1267 Qz1266 Qzb55 Qz1258 Qz124a Qz1249 Qz1264 Qz1265 Qz1037 Qz162.
Import Qz1285.
Theorem tail_extension_older_words {F}(start s t:state 64 F) h hp out sec live kinds x y z nib len child ret lo:
let call:=panLang.Call None(strlit "node_new_ext")[x;y;z] in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start call s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib len ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE & _ & BeE & _).
destruct(returning_tail_data s t _ _ ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Cn).
assert(Pe:witness_pool_at entry h hp out sec live kinds)by exact Pool.
destruct(witness_pool_new_ext start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(_ & _ & Old & _).
intros w Small;rewrite(f_equal fst MG:memory t=memory u);exact(Old w Small).
Qed.
Theorem split_end_older_words {F}(start s t:state 64 F) h hp out sec live kinds nib pl br ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_end s ->
witness_pool_at s h hp out sec live kinds ->live br ->
has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")br ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib pl ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) br ret Z R) as(-> & ->);auto. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
exact(tail_extension_older_words start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
Theorem split_binding_older_words {F}(start s t:state 64 F) h hp out sec live kinds node ek el rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_bind s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
has_word s(strlit "node")node ->has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(ek+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(rk+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds ek el ->witness_key_slice s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At) as Ms.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof Mem as((_ & Values & _) & _).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48 & D56 & _).
pose proof(pool_value_setter h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E) as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & u & Args & L & Run & End & ->).
assert(Enter:Qz7e.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt) by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))) by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))
by(apply load_field_word;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))
by(apply load_field_word;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn [extra.OPT_MMAP] in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(I1:witness_split_input callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:witness_split_input callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:witness_split_key callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(word_sub_n2w el pl Le1);rewrite <-(n2w_w2n pl) at 1;exact(witness_key_slice_suffix s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:witness_split_key callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(word_sub_n2w rl pl Le2);rewrite <-(n2w_w2n pl) at 1;exact(witness_key_slice_suffix s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
destruct(witness_split_body_paths start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)
as(-> & next & more & ks & P & R & T & G & Up & Old & Frz & PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ & _ & BZ & _).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state) in * end.
assert(Site:reached Qz1d.entry_call start leaf_split_end en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:has_word en(strlit "ek")ek /\has_word en(strlit "pl")pl /\has_word en(strlit "br")hp).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A & Pq & C).
assert(Pen:witness_pool_at en h next out sec more ks)by exact P.
assert(PE:witness_paths en(w2n next)lo more ks)by exact PZ.
assert(KE:witness_key_slice en(w2n next)lo more ks ek pl).
{ change(witness_key_slice z(w2n next)lo more ks ek pl).
apply(witness_key_slice_grow callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(witness_key_slice_prefix s _ lo live kinds ek el pl KsE Le1)]. }
intros w Small;etransitivity;[exact(split_end_older_words start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End w ltac:(lia))|exact(Frz w Small)].
Qed.
Theorem split_prefix_older_words {F}(start s t:state 64 F) h hp out sec live kinds node ek el rk rl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_prefix s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
has_word s(strlit "node")node ->has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds ek el ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old & _);pose proof KsR as(Incoming & _).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Qz30a.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:witness_pool_at after h hp out sec live kinds)by exact(witness_pool_same s after h hp out sec live kinds Mem G Pool).
pose proof(slice_same s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(slice_same s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->has_word s k w ->has_word after k w).
{ intros k w Ne W;unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W. }
pose proof(witness_paths_same s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(witness_key_slice_same s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(witness_key_slice_same s after _ _ _ _ _ _ Mem D BE KsR)as RA.
intros w Small;change(memory u w=memory s w);rewrite <-Mem.
apply(split_binding_older_words start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);
try(apply Lw;[discriminate 1|assumption]).
- unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(slice_suffix_nibble after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(slice_suffix_nibble after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
- exact Small.
Qed.
End Qz133b.

Module Qz133c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz778 Qz8d9 Qz933 Qz82e Qz909 Qz908 Qz8d5.
Import Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz36c Qz64 Qz1268 Qz1258 Qz1037 Qz162.
Import Qz875 Qz9b Qz125b Qz125d Qz1284.
Import Qz307 Qz625 Qz304 Qz43 Qzca.
Import Qz1286 Qz727 Qz427 Qz40c Qz8d4 Qzb59 Qzb33 Qzbae Qzb55 Qz89a Qz1265 Qz1264 Qz1249 Qz1266 Qz1267 Qz1269 Qz4c Qz3c Qz61.
Import Qz1287 Qz1288 Qz1283 Qz60 Qz3c5 Qz337 Qz1b.
Import Qz309 Qz30a Qz96 Qz30c Qz2ff Qz1 Qz124a Qz8c Qz626.
Import Qz133b Qz1289 Qz1285.
Theorem insert_leaf_older_words {F}(start s t:state 64 F) h hp out sec live kinds node rk rl ptr len ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__insert_into_leaf)s ->
witness_setter_at s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(witness_setter_at_pool s h ptr len hp out sec live kinds)St)as(Pool & V).
destruct(witness_paths_slice s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek & el & K & Lk & KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na Lk A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & Pv & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached Qz1d.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sen:witness_setter_at en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-.
rewrite leaf_probe_shape in Probe;apply returned_if_yes in Probe.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Probe) as(vs & pc & ls & rt & vq & z' & u' & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock en))z' _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(Wl:forall k w,k<>strlit "eq" ->has_word en k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:witness_setter_at entry h ptr len hp out sec live kinds).
{ unfold witness_setter_at,heap_ptr_at in *;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:has_word entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:has_word entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:has_word entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(replace_leaf_payload_writes entry u' node ptr len ret WN WPv WL Tail)as(Dt & Bt & Wt).
intros w Small Apart;change(memory u' w=memory s w);assert(Eq:memory entry=memory s)by exact(f_equal fst Obs).
rewrite <-Eq;destruct(classic(memory u' w=memory entry w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;exists node;split;[exact In|];pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp);rewrite Kn in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
destruct(Wt w Ne)as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Pm:witness_pool_at mid h hp out sec live kinds)by(apply(witness_pool_same en mid h hp out sec live kinds Mem G);exact Pool).
intros w Small _;change(memory z w=memory s w);rewrite <-(Mem:memory mid=memory s).
apply(split_prefix_older_words start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn);
try(unfold has_word;rewrite Loc;assumption).
+ exact V.
+ exact HAl.
+ exact(witness_paths_same en mid _ _ _ _ Mem D BE WP).
+ exact(witness_key_slice_same en mid _ _ _ _ _ _ Mem D BE KsE).
+ exact(witness_key_slice_same en mid _ _ _ _ _ _ Mem D BE KsR).
+ exact Run.
+ exact Small.
Qed.
Theorem leaf_choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ins_leaf s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_leaf,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(assignment_call _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold ins_leaf,assign_r in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:Qz7e.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:has_word c(strlit "node")node /\has_word c(strlit "rk")(key+level)%w /\has_word c(strlit "rl")(klen-level)%w /\
has_word c(strlit "vptr")vp /\has_word c(strlit "vlen")vn).
{ unfold c,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4 & H5).
assert(Sc:witness_setter_at c h vp vn hp out sec live kinds)by(apply(proj2(witness_setter_at_pool c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:witness_paths c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix s _ lo live kinds key klen(w2n level)HpL Ks Le). }
exact(insert_leaf_older_words start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call).
Qed.
End Qz133c.

Module Qz133d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz778 Qz8d9 Qz933 Qz82e Qz909 Qz908 Qz8d5.
Import Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz36c Qz64 Qz1268 Qz1258 Qz1037 Qz162.
Import Qz875 Qz9b Qz125b Qz125d Qz1284.
Import Qz307 Qz625 Qz304 Qz43 Qzca.
Import Qz1286 Qz727 Qz427 Qz40c Qz8d4 Qzb59 Qzb33 Qzbae Qzb55 Qz89a Qz1265 Qz1264 Qz1249 Qz1266 Qz1267 Qz1269 Qz4c Qz3c Qz61.
Import Qz1287 Qz1288 Qz1285 Qz1283 Qz60 Qz3c5 Qz337 Qz1b.
Import Qz309 Qz30a Qz96 Qz30c Qz2ff Qz1 Qz124a Qz8c Qz626.
Import Qz1289 Qz154 Qz50.
Theorem new_leaf_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ins_new_leaf s ->
choice_pre s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_new_leaf,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & _ & _) Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(assignment_call _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold ins_new_leaf,assign_r in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:Qz7e.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hc:has_word callee(strlit "nib")(key+level)%w /\has_word callee(strlit "nlen")(klen-level)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(_ & _ & Old & _).
exact Old.
Qed.
Theorem branch_value_older_words {F}(s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_branch_value,s)=(None,t) ->forall w,~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
unfold ins_branch_value in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & Rest);destruct(seq_done _ _ _ _ Rest)as(u2 & W2 & A3).
destruct(header_store s u (strlit "node") node 160 (lv "vptr") vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u(strlit "vlen")vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u u2 (strlit "node") node 168 (lv "vlen") vn Nu Vu W2) as(Lu2 & Gu2 & S2).
destruct(assignment_state _ _ _ _ A3)as(rv & Rv & ->).
assert(Nu2:has_word u2(strlit "node")node) by(unfold has_word;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as <-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ W2)as(D2 & _ & B2 & _).
intros w Outside;change(memory u2 w=memory s w);rewrite S2,S1.
destruct(decide _)as[->|_];[|destruct(decide _)as[->|_];[|reflexivity]].
all:exfalso;apply Outside;exists node;split;[exact In|];rewrite Kn;cbn[trie_block_bytes];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem branch_down_older_words {F}(s t:state 64 F):
code s=guest_table -> evaluate(ins_branch_down,s)=(None,t) ->memory t=memory s.
Proof. intros C Run;exact(f_equal (@memory 64 F)(pure_frame ins_branch_down ltac:(vm_compute;reflexivity) s t None C Run)). Qed.
End Qz133d.

Module Qz133e.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz778 Qz8d9 Qz933 Qz82e Qz909 Qz908 Qz8d5.
Import Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz36c Qz64 Qz1268 Qz1258 Qz1037 Qz162.
Import Qz875 Qz9b Qz125b Qz125d Qz1284.
Import Qz307 Qz625 Qz304 Qz43 Qzca.
Import Qz1286 Qz727 Qz427 Qz40c Qz8d4 Qzb59 Qzb33 Qzbae Qzb55 Qz89a Qz1265 Qz1264 Qz1249 Qz1266 Qz1267 Qz1269 Qz4c Qz3c Qz61.
Import Qz1287 Qz1288 Qz1285 Qz1283 Qz60 Qz3c5 Qz337 Qz1b.
Import Qz309 Qz30a Qz96 Qz30c Qz2ff Qz1 Qz124a Qz8c Qz626.
Import Qz1289 Qz154 Qz50.
Theorem extension_choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ins_ext s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->
has_word s(strlit "go")(n2w 0) ->
evaluate(ins_ext,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(witness_paths_slice s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg & sl & K32 & K40 & KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph & _ & _ & Edges & _) & _).
assert(Lc:live_child live child)by(destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold ins_ext in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & A1 & R1 & ->).
pose proof(node_field_value s node 32 seg v1 N K32 A1) as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s) in *.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:has_word a1(strlit "node")node) by(unfold a1;apply bind_other;[discriminate|exact N]).
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & A2 & R2 & ->).
pose proof(node_field_value a1 node 40 sl v2 N1 K40 A2) as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1) in *.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->has_word s k w ->has_word a2 k w)
by(intros k w X Y W;unfold a2,a1;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ R2)as Ck.
destruct(normal_bind _ _ _ _ _ _ _ R2) as (vs & b & ls & sh & pv & z & u3 & Args & Look & Cpl & Rest & ->).
assert(Seg2:has_word a2(strlit "seg")seg)by(unfold a2;apply bind_other;[discriminate|apply bind_same]).
assert(Sl2:has_word a2(strlit "sl")sl)by apply bind_same.
assert(K2:has_word a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:has_word a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:has_word a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code guest_table(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite <-C;exact Look).
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl) as Obs.
assert(Enter:Qz7e.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Qz30a.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")sl /\has_word en(strlit "bl")(klen-level)%w) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl) as(pl & -> & B1 & B2).
rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st) in * end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3 & _ & Be3 & _).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->has_word s k w ->has_word a3 k w).
{ intros k w X Y Z W;unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:has_word a3(strlit "pl")pl)by apply bind_same.
assert(Sl3:has_word a3(strlit "sl")sl)by(unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl) then n2w 1 else n2w 0)))
by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(continuation_run _ _ _ _ _ _ _ _ _ _ _
Enter Cpl eq_refl eq_refl))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(branch_run _ _ _ a3 _ G))as AtB.
assert(Kp:has_word a3(strlit "key")key)by(apply W3;[discriminate..|exact K]).
assert(Klp:has_word a3(strlit "klen")klen)by(apply W3;[discriminate..|exact Kl]).
assert(Lvp:has_word a3(strlit "level")level)by(apply W3;[discriminate..|exact Lv]).
assert(Np:has_word a3(strlit "node")node)by(apply W3;[discriminate..|exact N]).
assert(Vpp:has_word a3(strlit "vptr")vp)by(apply W3;[discriminate..|exact Vp]).
assert(Vnp:has_word a3(strlit "vlen")vn)by(apply W3;[discriminate..|exact Vn]).
assert(Gop:has_word a3(strlit "go")(n2w 0))by(apply W3;[discriminate..|exact Go]).
assert(Segp:has_word a3(strlit "seg")seg)by(unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Seg2]).
assert(Pool3:witness_pool_at a3 h hp out sec live kinds)by exact(witness_pool_same s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:witness_paths a3(w2n hp)lo live kinds)by exact(witness_paths_same s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:witness_key_slice a3(w2n hp)lo live kinds key klen)by exact(witness_key_slice_same s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
destruct(bool_decide(pl=sl))eqn:Eq.
- rewrite take_true in Rest by exact G.
pose proof(pure_frame ins_ext_match ltac:(vm_compute;reflexivity) a3 u3 None (eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C) Rest)as Same.
intros w _;change(memory u3 w=memory s w);rewrite(f_equal (@memory 64 F)Same:memory u3=memory a3),Mem3;reflexivity.
-
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite take_false in Rest by exact G.
unfold ins_ext_split in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ Rest)as Ck2.
destruct(normal_bind _ _ _ _ _ _ _ Rest) as (vs2 & b2 & ls2 & sh2 & bv & z5 & u5 & Args2 & Look2 & Split & Cont & ->).
assert(Enter2:Qz7e.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)
by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP guest_table(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(function_body guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as <-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:has_word c(strlit "node")node /\has_word c(strlit "rk")(key+level)%w /\has_word c(strlit "rl")(klen-level)%w /\
has_word c(strlit "vptr")vp /\has_word c(strlit "vlen")vn /\has_word c(strlit "pl")pl).
{ unfold c,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn & Hrk & Hrl & Hvp & Hvn & Hpl).
assert(Pc:witness_pool_at c h hp out sec live kinds)by exact Pool3.
assert(Pac:witness_paths c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:witness_key_slice c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as <-;exact LtS. }
destruct(witness_split_extension start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1 & more & ks & P1 & Rh1 & G1 & Up1 & Old1 & Q1) & Dz5 & Bz5 & Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->has_word a3 k w ->has_word e k w)by(intros k w X W;unfold e;apply bind_other;[congruence|exact W]).
assert(Br5:has_word e(strlit "br")hp)by apply bind_same.
assert(Pe1:witness_pool_at e h hp1 out sec more ks)by exact P1.
assert(Qe1:witness_paths e(w2n hp1)lo more ks)by exact Q1.
assert(PlE:has_word e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold has_word in PlE;rewrite PlE;reflexivity).
destruct(if_eval_word e _ _ _ u5 GE Cont)as(gw & Gw & Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+ destruct(assignment_call _ _ _ _ _ Rb) as(vs3 & pc3 & ls3 & rt3 & v3 & z6 & Args3 & Look3 & Call3 & ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold assign_r in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:Qz7e.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
assert(Se:has_word e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:has_word e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn [extra.OPT_MMAP eval lv] in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as <-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in * end.
assert(Hx:has_word c3(strlit "nib")seg /\has_word c3(strlit "nlen")pl /\has_word c3(strlit "child")hp).
{ unfold c3,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1 & X2 & X3).
assert(Pc3:witness_pool_at c3 h hp1 out sec more ks)by exact P1.
destruct(witness_pool_new_ext start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(_ & _ & Old & _).
intros w Small;change(memory z6 w=memory s w);rewrite Old by lia;exact(Mm5 w Small).
+ destruct(assignment_state _ _ _ _ Rb)as(rv & Rv & ->);exact Mm5.
Qed.
End Qz133e.

Module Qz133f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz778 Qz8d9 Qz933 Qz82e Qz909 Qz908 Qz8d5.
Import Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz36c Qz64 Qz1268 Qz1258 Qz1037 Qz162.
Import Qz875 Qz9b Qz125b Qz125d Qz1284.
Import Qz307 Qz625 Qz304 Qz43 Qzca.
Import Qz1286 Qz727 Qz427 Qz40c Qz8d4 Qzb59 Qzb33 Qzbae Qzb55 Qz89a Qz1265 Qz1264 Qz1249 Qz1266 Qz1267 Qz1269 Qz4c Qz3c Qz61.
Import Qz1287 Qz1288 Qz1285 Qz1283 Qz60 Qz3c5 Qz337 Qz1b.
Import Qz309 Qz30a Qz96 Qz30c Qz2ff Qz1 Qz124a Qz8c Qz626.
Import Qz133c Qz133d Qz133e Qz1289.
Theorem kind_choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ins_kind s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_kind,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool & _ & _ & _ & _ & K & Kl & Lv & Vp & Vn & N & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold ins_kind in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(vk & u & Ek & Body & ->).
pose proof(increment_eval _ _ _ (n2w 0) N)as A0;unfold increment in A0.
destruct(load_scalar_word s _ _ vk A0 Ek)as(tag & -> & Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=trie_block_tag(kinds node)).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(T & _);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->has_word s k0 w ->has_word s1 k0 w)by(intros k0 w X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(K1:has_word s1(strlit "k")tag)by apply bind_same.
destruct(seq_done _ _ _ _ Body)as(u1 & Gd & Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0) then n2w 1 else n2w 0)))
by(pose proof K1 as K1';unfold has_word in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(mpt_fail_taken(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(mpt_fail_guard _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(seq_done _ _ _ _ Rest1)as(u2 & Inv & Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:choice_pre s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1 & P2 & P3 & P4 & P5 & _ & _ & _ & _ & _ & _ & P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(choice_pre_invalidate s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2 & Loc2).
assert(W2:forall k0 w,has_word s1 k0 w ->has_word u2 k0 w)by(intros k0 w X;unfold has_word;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:has_word u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:has_word u2(strlit "k")tag)by(apply W2;exact K1).
intros w Small Apart;change(memory u w=memory s w).
assert(Old:memory u2 w=memory s w).
{ destruct(invalidate_call_words s1 u2 node C (W1 (strlit "node") node ltac:(discriminate) N) Inv)as(_ & Words).
rewrite Words;destruct(decide _)as[Hit|_];[|reflexivity].
exfalso;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In);pose proof(trie_minimum_block(kinds node));pose proof(w2n_lt hp);
destruct Hit as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia. }
rewrite <-Old.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1) then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold has_word in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2) then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold has_word in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite take_true in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(leaf_choice_older_words start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp w Small Apart).
- cbn in Tag;subst tag;rewrite take_false in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite take_true in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(extension_choice_older_words start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp w Small).
- cbn in Tag;subst tag;rewrite take_false in Disp by exact G1.
rewrite take_false in Disp by exact G2.
pose proof Pre2 as(_ & _ & _ & _ & _ & _ & Kl2 & Lv2 & _).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen) then n2w 1 else n2w 0)))
by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold has_word in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold ins_branch in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+ rewrite take_true in Disp by exact GL.
exact(branch_value_older_words u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp w Apart).
+ rewrite take_false in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
apply(f_equal(fun m=>m w)(branch_down_older_words u2 u (path_code _ _ (proj1 M) _ _ AtD) Disp)).
Qed.
Theorem choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ins_choice s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_choice,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0) then n2w 1 else n2w 0)))
by(pose proof N as N';unfold has_word in N';cbn[eval lv];rewrite N';reflexivity).
unfold ins_choice in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite take_true in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
intros w Low _;exact(new_leaf_older_words start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run w Low).
- rewrite take_false in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(kind_choice_older_words start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End Qz133f.

Module Qz1340.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz778 Qz8d9 Qz933 Qz82e Qz909 Qz908 Qz8d5.
Import Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz36c Qz64 Qz1268 Qz1258 Qz1037 Qz162.
Import Qz875 Qz9b Qz125b Qz125d Qz1284.
Import Qz307 Qz625 Qz43 Qzca.
Import Qz1286 Qz427 Qz40c Qz8d4 Qzb59 Qzb33 Qzbae Qz89a Qz1265 Qz1264 Qz1249 Qz1266 Qz1267 Qz1269 Qz4c Qz61.
Import Qz1287 Qz1288 Qz1285 Qz1283 Qz60 Qz3c5 Qz337.
Import Qz309 Qz30a Qz96 Qz30c Qz2ff Qz1 Qz124a Qz8c Qz626.
Import Qz1289 Qz727 Qz2cb Qz304 Qz7a Qz308 Qz1b Qz3c Qz159 Qzb55 Qz465.

Import Qz128a Qz133f Qz154 Qz50.
Theorem insertion_row_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node slot res:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start ins_row s ->
ins_inv s h hp out sec live kinds lo key klen level vp vn node slot res ->
evaluate(ins_row,s)=(None,t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At(Pre & Sl & Rs & Lr & Cur) Run.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
unfold ins_row in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & E1 & R1 & ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & E2 & R2 & ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(normal_decl _ _ _ _ _ _ R2)as(v3 & u3 & E3 & R3 & ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(normal_decl _ _ _ _ _ _ R3)as(v4 & u4 & E4 & R4 & ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(seq_done _ _ _ _ R4)as(s5 & Ga & Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(Qz728.assigned_value _ _ _ _ Ga)as(vg & Eg & ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->
has_word s k w ->has_word(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]]]. }
assert(Pre5:choice_pre(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))
h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with choice_pre ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in * end.
assert(Go5:has_word s5(strlit "go")(n2w 0))by apply bind_same.
destruct(seq_done _ _ _ _ Rest)as(s6 & Ch & Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:ins_choice_site ins_choice=true)by(vm_compute;reflexivity).
destruct(reached_choice_aligned start s5 ins_choice hp M B Site AtC(proj1 Pool))as(HAl & _).
destruct(choice_row start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)
as(hp' & more & ks & r & P6 & Q6 & G6 & U6 & O6 & R6 & L6 & Fr & Kp & Chs).
destruct(seq_done _ _ _ _ Tail)as(s7 & Wp & Rot).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blk & _).
assert(Par:slot<>n2w 0 ->exists parent,more parent /\child_slot_of ks parent slot /\r<>parent).
{ intros Nz;destruct Cur as[Z|(par & Ip & Cs & Np)];[contradiction|].
destruct(O6 par Ip)as(Mp & Kq);exists par;split;[exact Mp|split;[unfold child_slot_of in *;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(trie_minimum_block(kinds par));lia. }
assert(Sl6:has_word s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:has_word s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(write_parent_cells s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
intros w Small Apart.
assert(Same6:memory s6 w=memory s w)by(exact(choice_older_words start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch w Small Apart)).
assert(Same7:memory s7 w=memory s6 w).
{ destruct(classic(memory s7 w=memory s6 w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;destruct(Cells w Ne)as(n & In & L & R);destruct(U6 n In)as[Was|Above];[|lia].
exists n;destruct(O6 n Was)as(_ & Eq);rewrite Eq in R;auto. }
lazymatch type of Rot with evaluate(_,_)=(None,?last)=>change(memory last w=memory s w);
pose proof(pure_frame rotate_cursor ltac:(vm_compute;reflexivity) s7 last None
(eq_trans(evaluate_code_invariant _ _ _ _ Wp)(eq_trans(evaluate_code_invariant _ _ _ _ Ch)(path_code _ _ (proj1 M) _ _ AtC))) Rot)as Eq;
rewrite(f_equal (@memory 64 F)Eq:memory last=memory s7),Same7;exact Same6 end.
Qed.
Theorem insertion_loop_older_words {F}(start:state 64 F) h out sec lo key klen vp vn:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node slot res,reached Qz1d.entry_call start(While descent_guard insert_row)s ->
ins_inv s h hp out sec live kinds lo key klen level vp vn node slot res ->has_word s(strlit "go")(n2w 1) ->
evaluate(While descent_guard insert_row,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds level node slot res At Inv Go E w Small Apart.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1d.entry_call start insert_row(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite insert_row_shape in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
pose proof(insertion_row_older_words start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row' w Small Apart)as Same.
destruct(ins_row_step start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')
as[Done|(hp' & more & ks & n' & sl' & lv' & rs' & Inv' & Gr & Go')].
+ pose proof Done as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Gz).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exact Same.
+ assert(Next:reached Qz1d.entry_call start(While descent_guard insert_row)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
change(memory u w=memory s w)in Same;rewrite <-Same;apply(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E w).
* destruct Gr as(Rise & _);lia.
* intros(n & In & L & R);destruct Gr as(_ & Old & Born);destruct(Born n In)as[Was|Above];[|lia].
apply Apart;exists n;destruct(Old n Was)as(_ & Eq);rewrite Eq in R;auto.
Qed.
End Qz1340.

Module Qz1341.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import alignment.
Import Qz87c Qz6be Qz6bc Qz54c Qz92c Qz778 Qz8d9 Qz933 Qz82e Qz909 Qz908 Qz8d5.
Import Qz1263 Qz90e Qz19d.
Import Qz8f2 Qz383 Qz8f3 Qz63 Qz899 Qz3ac Qz8f4 Qz87b Qz630 Qz36c Qz64 Qz1268 Qz1258 Qz1037 Qz162.
Import Qz875 Qz9b Qz125b Qz125d Qz1284.
Import Qz307 Qz625 Qz43 Qzca.
Import Qz1286 Qz427 Qz40c Qz8d4 Qzb59 Qzb33 Qzbae Qz89a Qz1265 Qz1264 Qz1249 Qz1266 Qz1267 Qz1269 Qz4c Qz61.
Import Qz1287 Qz1288 Qz1285 Qz1283 Qz60 Qz3c5 Qz337.
Import Qz309 Qz30a Qz96 Qz30c Qz2ff Qz1 Qz124a Qz8c Qz626.
Import Qz1289 Qz727 Qz2cb Qz304 Qz7a Qz308 Qz1b Qz3c Qz159 Qzb55 Qz465.

Import Qz128a Qz1340 Qz124b Qz1249 Qz90c Qz8d3 Qz8d2 Qz6d3 Qz46.
Import Qz314 Qz49 Qz3ac.
(* _mpt_insert_node: result:=0, slot:=0, go:=1 establish the walk invariant; the loop then publishes the result. *)
Theorem insert_body_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__mpt_insert_node)s ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->has_word s k w ->has_word entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]. }
assert(Inv:ins_inv entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply bind_other;[discriminate|apply bind_same].
- unfold entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]].
- now left.
- now left. }
assert(Go:has_word entry(strlit "go")(n2w 1))by(unfold entry;apply bind_same).
destruct(ins_loop start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0) Site Inv Go Loop)
as(hp' & more & ks & r & P & Q & Gr & R & L & _).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->).
exact(insertion_loop_older_words start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0) Site Inv Go Loop).
Qed.
Theorem insert_call_older_words {F}(start s t:state 64 F) h hp out node sec live kinds key len vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->witness_path_graph_at s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
witness_paths s(w2n hp)region live kinds ->path_fresh_floor region<=w2n key ->aligned 3 key ->graph_key_buffer s(w2n hp)live kinds key len ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
evaluate(insert_set_call,s)=(None,t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & SP & PA).
destruct Handle as(_ & Sec).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Hw:has_word entry(strlit "node")node /\has_word entry(strlit "key")key /\has_word entry(strlit "klen")len /\
has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "vptr")vp /\has_word entry(strlit "vlen")vn).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N & K & Kl & Lv & Vp & Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1 & _)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:choice_pre entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply path_allowed_fresh;exact(nibble_cells_above key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
exact(insert_body_older_words start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run).
Qed.
End Qz1341.

Module Qz1342.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz8d6 Qz8d1 Qz8d4 Qz8d5.
Import Qz8d7.
Import Qz90e Qz90f Qz90c.
Import alignment.
Import Qz908 Qz909 Qz895 Qz87e.
Import Qz124b Qz162 Qz1037 Qz1249 Qz124a Qz1265 Qz1270 Qz124c.
Theorem setter_key_binding_room {F}(start st before:state 64 F)h hp bytes:
(forall hashed,40<=2*key_words hashed bytes) ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body st ->
has_word st(strlit "m")h ->heap_ptr_at st hp ->has_word st(strlit "klen")bytes ->
child_run setter_body st setter_root_site before ->
exists next,heap_ptr_at before next /\w2n hp+40<=w2n next /\aligned 3 next.
Proof.
intros Size M B Site Hm Hp Klen Edge.
destruct(reached_setter_conversion start st M B Site) as(base & n & Ptr & Lim & K & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
unfold has_word in K,Klen;rewrite Klen in K;injection K as <-.
destruct(trie_key_encoding entry z hp bytes val C Hp Lim En Fit Exec)
as(hashed & More & (_ & Next & _ & _) & _).
exists(heap_next hp(n2w(2*key_words hashed bytes)));split;[exact Next|split;[|apply aligned_align]].
specialize(Size hashed).
lia.
Qed.
End Qz1342.

Module Qz1343.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qz124b Qz1282 Qz1269 Qz128a Qz128c Qz124a Qz7e Qz19d Qz1d Qz17 Qz89e Qz886 Qz4be Qz1 Qz5 Qz3 Qz89f Qz908 Qz90c Qz8d2 Qz8d3 Qz191 Qz63 Qz2a0 Qz49 Qz3c Qz1266 Qz308 Qz31f Qz8a1 Qz4bf Qz61 Qz89c Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2ff Qz133a Qz657 Qz162 Qz1341 Qz12ba Qz1342 Qz8ce Qz909.
Theorem positive_replay_setter_words {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret bytes:
(bytes=n2w 20 \/bytes=n2w 32) ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
has_word s(strlit "klen")bytes ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next,heap_ptr_at t next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros Width M B At H P L Pnz Lnz Val Graph Gap Room Paths Klen Run.
set(region:=OutsideInterval(key_workspace_end out)(w2n h)end_)in *.
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(setter_key_binding_room start s en h hp bytes ltac:(destruct Width as[->| ->];intros [];vm_compute;discriminate || reflexivity) M B At H (proj1 Graph) Klen Edge)as(next0 & Ptr0 & Room0 & AlTop).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(setter_binding_older_words start s en h hp out M B At H (proj1 Graph) Hash ltac:(unfold key_workspace_end in Above;lia) Edge)as Older.
destruct(protected_key_binding start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
pose proof(proj1 Data)as Ptr1;unfold heap_ptr_at in Ptr0,Ptr1;rewrite Ptr1 in Ptr0;injection Ptr0 as <-.
assert(Locs:has_word en(strlit "vptr")vp /\has_word en(strlit "vlen")vn).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")vp /\has_word caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_false _ _ _ _ G)in Step.
destruct(witness_insert_set_region start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
pose proof(insert_call_older_words start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as Outside.
destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(Globals & _ & Writes).
destruct(insert_preserves_alignment caller before None (path_mapped _ _ _ _ M Visit)(ex_intro _ top(conj Ptr1 AlTop))Step Logic.I)as(top2 & H2 & Al2).
pose proof(proj1 Pool)as PoolHp;unfold heap_ptr_at in PoolHp;rewrite PoolHp in H2;injection H2 as <-.
exists next;split;[unfold heap_ptr_at;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=Some(ValWord next));rewrite Globals;exact(proj1 Pool)|split;[exact Al2|split;[lia|]]].
intros w Lo Hi Away Clear;change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite Outside by(first[lia|exact Clear]);exact(Older w Lo Hi).
Qed.


Theorem positive_account_setter_words {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
has_word s(strlit "klen")(n2w 20) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next,heap_ptr_at t next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
exact(positive_replay_setter_words start s t h hp out root sec live kinds vp vn end_ ret (n2w 20)(or_introl eq_refl)).
Qed.
End Qz1343.

Module Qz1344.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Theorem trie_update_framed_rows {F}(s t:state 64 F)h hp next out root r sec live kinds more ks p ret:
witness_path_graph_at s h hp out root sec live kinds ->witness_path_graph_at t h next out r sec more ks ->
ins_grown hp live kinds next more ks ->replay_path_origins s t hp live kinds more ks ->
aligned 3 next ->w2n hp+24<=w2n next ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
(forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w) ->
forall row,truncate_row s hp row ->key_workspace_end out<=w2n(table_address row) ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
truncate_row t next row /\forall w,replay_trie_cells t h next r sec more ks w ->table_cell_away next row w.
Proof.
intros G End Grow Origin AlEnd Space Run Words row Row Early Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);split.
- apply(replay_cache_segment_frame s t hp row next Row (proj1 Grow) D Byte).
intros b n w Seg C;destruct(replay_segment_interval s hp row b n w(proj1 Row)Seg C)as(Low & High).
assert(Off:~replay_trie_cells s h hp root sec live kinds w)by(intro It;exact(cache_segment_excludes_packet hp row w b n(Away w It)Seg C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(cache_segment_outside_live s h hp root sec live kinds row b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Seg|exact C]].
- apply(insertion_cache_cells s t h hp next out root r sec live kinds more ks row hp (proj1 Row) ltac:(pose proof G as(_ & _ & Hroom & Floor & _);unfold key_workspace_end in Floor;change(w2n sponge_frontier)with 2701132496 in Floor;lia) (N.le_refl _) ltac:(lia) AlEnd End Grow Origin Away).
Qed.
End Qz1344.

Module Qz1345.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qz124b Qz1282 Qz1269 Qz128a Qz128c Qz124a Qz7e Qz19d Qz1d Qz17 Qz89e Qz886 Qz4be Qz1 Qz5 Qz3 Qz89f Qz908 Qz90c Qz8d2 Qz8d3 Qz191 Qz63 Qz2a0 Qz49 Qz3c Qz1266 Qz308 Qz31f Qz8a1 Qz4bf Qz61 Qz89c Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12b9 Qz12b7 Qz869.
Import Qz12ba Qz8ce Qz909.
Import lemmas.
Import Qz1342 Qz162 Qz126a Qz1270 Qz124c Qz1249.
Theorem zero_setter_path_origins {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:
has_word s(strlit "klen")(n2w 20) ->
key_workspace_end out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")(n2w 0) ->has_word s(strlit "vlen")(n2w 0) ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\w2n hp+40<=w2n next /\replay_path_origins s t hp live kinds more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros Klen FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=InheritedOrFresh (w2n hp)(fun x=>witness_path_cells s live kinds(n2w x))).
assert(Origin:witness_paths s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(setter_key_binding_room start s en h hp (n2w 20) ltac:(intros [];vm_compute;discriminate || reflexivity) M B At H (proj1 Graph) Klen Edge)as(top0 & Top0 & Big & Al0).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(setter_binding_older_words start s en h hp out M B At H (proj1 Graph) Hash ltac:(unfold key_workspace_end in Above;lia) Edge)as Older.
destruct(protected_key_binding start s en h hp out root sec live kinds (n2w 0) (n2w 0) region M B At H Graph (zero_setter hp h kinds live) Origin Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
pose proof(proj1 Data)as Top1;unfold heap_ptr_at in Top0,Top1;rewrite Top1 in Top0;injection Top0 as <-.
assert(Locs:has_word en(strlit "vptr")(n2w 0) /\has_word en(strlit "vlen")(n2w 0)).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")(n2w 0) /\has_word caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_true _ _ _ _ G)in Step.
destruct(witness_delete_set_region_framed start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia) Fresh Al Buf Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child & Outside).
assert(Zone:witness_paths before(w2n next)(OutsideInterval low (w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Newer].
- rewrite n2w_w2n in Was;destruct Was as(oldnode & oldkey & oldlen & WA & WK & WP & WL & WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply path_allowed_fresh;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(publish_updated_floor_region before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool Zone Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ split;[lia|]. split.
2:{ intros w Lo Hi Away Clear;destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite (Outside w ltac:(lia) Clear);exact(Older w Lo Hi). }
destruct Pool as(_ & _ & _ & _ & _ & Apart & Blocks & _).
destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
assert(Change:writes_within(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:disjoint_cells(cells(witness_memory h next ks more))(fun a=>a=h)).
{ intros a(n & In & Lower & Upper) ->;destruct(Apart n In);lia. }
pose proof(frame_path_region before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n & k & l & In & K & Pk & Ln & Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right]. }

split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End Qz1345.

Module Qz1346.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc77 Qz316 Qz5dd Qz78e Qz31a Qz2f4 Qz40a Qz17 Qz7e Qz1 Qz5 Qz3 Qz12bc Qz1a2.
Open Scope N_scope.
Local Abbreviation setter:=(function_body guestFn_mpt_set).
Local Example marked_setter:check_marks [] setter=true /\writes_other_heap setter=true /\excludes_site mem_init_mark after_memory_init setter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem returning_trie_setter_frontier {F}(s t:state 64 F) args body ls rt ret low:
code s=guest_table ->allocated_through low(globals s) ->Qz7e.entry_call s(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Init (vs & _ & Lookup & _) Run.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0064.Qz12bc.setter_decl Lookup)as ->.
destruct marked_setter as(K & Pure & No).
exact(returning_marked_heap_floor setter (set_locals ls(dec_clock s)) t low ret C K Pure No Init Run).
Qed.
End Qz1346.

Module Qz1347.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import Qz17 Qz1346 Qz88b Qz316 Qz319 Qz43b Qz31c Qz31a Qz31f Qz7e Qz19d Qz1d Qz1 Qz5 Qz3 Qz886.
Open Scope N_scope.
Theorem reached_setter_return_heap {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body s ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->heap_in_range t.
Proof.
intros M B At Run;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(eq_trans(path_base_address _ _ _ _ At)B)as Bs.
pose proof(setter_site_heap start s setter_body M B eq_refl At)as Init.
destruct Qz1346.marked_setter as(Marks & Pure & _).
assert(Rel:releases_in_range_from setter_body s 0).
{ apply(all_release_values_valid setter_body s C Marks);intros lower Old key sh tail st Visit Low.
exact(reached_heap_observer setter_body s lower C Bs Old Init Pure _ st Visit eq_refl Low). }
exact(heap_run_post setter_body s 0 C Bs Rel (setter_body,s)(reached_root _ _)Pure _ t Run Logic.I (N.le_0_l _)Init).
Qed.
End Qz1347.

Module Qz1348.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Theorem account_setter_framed_graph {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))more ks /\
ins_grown hp live kinds next more ks /\replay_path_origins s t hp live kinds more ks /\
(forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w) /\
forall row,truncate_row s hp row ->key_workspace_end out<=w2n(table_address row) ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
truncate_row t next row /\forall w,replay_trie_cells t h next r sec more ks w ->table_cell_away next row w.
Proof.
intros M B Sites At H P L K Cases G Paths Run;pose proof G as(Hp & _ & Room & Floor & _).
assert(Answer:exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))more ks /\
ins_grown hp live kinds next more ks /\w2n hp+40<=w2n next /\replay_path_origins s t hp live kinds more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w).
{ destruct Cases as[(-> & ->)|(PN & LN & Val)].
- exact(zero_setter_path_origins start s t h hp out root sec live kinds (w2n h+16) ret _ K (N.le_refl _) ltac:(lia) M B Sites At H P L G ltac:(lia) Room Paths Run).
- destruct(positive_setter_path_origins start s t h hp out root sec live kinds vp vn (w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths Run)as(next & r & more & ks & End & Zone & Grow & Origin).
destruct(positive_account_setter_words start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths K Run)as(top & Ht & Al & Size & Words).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Ht,Final;rewrite Final in Ht;injection Ht as <-.
exists next,r,more,ks;exact(conj End(conj Zone(conj Grow(conj Size(conj Origin Words))))). }
destruct Answer as(next & r & more & ks & End & Zone & Grow & Size & Origin & Words).
destruct(reached_setter_return_heap start s t ret M B At Run)as(top & Ht & _ & _ & Al).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Final;rewrite Final in Ht;injection Ht as <-.
exists next,r,more,ks;split;[exact End|split;[exact Zone|split;[exact Grow|split;[exact Origin|split;[exact Words|]]]]].
exact(trie_update_framed_rows s t h hp next out root r sec live kinds more ks setter_body ret G End Grow Origin Al ltac:(lia) Run Words).
Qed.
End Qz1348.

Module Qz1349.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz124a Qz1330 Qz1331 Qz132f Qz1332 Qz12f0 Qz126c Qz1256 Qz130f Qz891 Qz436 Qz890 Qz12cd Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qze1d Qz89f.
Local Opaque evaluate guest_table.
Theorem allocated_account_contents {F}(s t last:state 64 F)cache h hp out root sec row live kinds region key a als art val xs body ls rt ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
table_address row=cache ->table_bytes row=20 ->truncate_row s hp row ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
w2n out+32<=w2n cache ->
Qz7e.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->
Qz7e.entry_call bound(strlit "encode_account")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\truncate_row last (heap_next hp(n2w 128))row /\
witness_path_graph_at last h (heap_next hp(n2w 128))out root sec live kinds /\witness_paths last(w2n(heap_next hp(n2w 128)))region live kinds /\
(forall w,replay_trie_cells last h (heap_next hp(n2w 128))root sec live kinds w ->table_cell_away (heap_next hp(n2w 128))row w) /\
exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\setter_value (heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Addr Size Row G Paths Apart Early Alloc Run bound Arg Enter Enc.
destruct(allocated_account_region s t last h hp out root sec live kinds key a als art val xs body ls rt ret region
C Lim Al G Paths Alloc Run Arg Enter Enc)as(Ptr & Graph & Zone & Payload).
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0063.Qz126c.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s)) t _ val C Narg Run)
as(old & Hp & Grow & _ & V & Mem & Glob).
rewrite Ptr in V;injection V as <-.
assert(Cb:code bound=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(checked_scalar_call_argument bound _ xs body ls rt _ _ _ 4%nat _ _ Cb Enter ProofBatch0063.Qz126c.account_decl eq_refl Arg)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (key,val))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[rewrite Ptr in Ev;injection Ev as <-|contradiction].
assert(Hash:FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord out)).
{ unfold bound;cbn[set_var set_locals globals];rewrite Glob,FLOOKUP_UPDATE;exact(proj1(proj2 G)). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(returning_account_encoder_frame(set_locals ls(dec_clock bound))last hp ret Cb Dst Room
ltac:(intros ptr Found;change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr))in Found;rewrite Hash in Found;injection Found as <-;pose proof(w2n_lt cache);lia) Enc)as(buf & Buf & _ & Words).
change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord buf))in Buf;rewrite Hash in Buf;injection Buf as <-.
assert(Old:forall w,w2n out+32<=w2n w ->w2n w+8<=w2n hp ->memory last w=memory s w).
{ intros w L R;rewrite Words by(first[left;lia|right;lia]);exact(f_equal(fun m=>m w)Mem). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Enc)as(D2 & _ & Byte2 & _).
pose proof(Grow Lim)as Rise.
split;[exact Ptr|split;[|split;[exact Graph|split;[exact Zone|split;[|exact Payload]]]]].
- apply(replay_cache_segment_frame s last hp row (heap_next hp(n2w 128)) Row ltac:(lia) (eq_trans D2 D)(eq_trans Byte2 Byte)).
intros b n w Seg Cell;destruct(replay_segment_interval s hp row b n w(proj1 Row)Seg Cell);apply Old;rewrite ?Addr in *;lia.
- intros w In;apply(away_cell_later hp (heap_next hp(n2w 128)) row w ltac:(lia)),Apart.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(same_graph_cells s last h hp _ root sec live kinds Blocks _ w In).
intros x Cell;destruct(graph_word_range s h hp out root sec live kinds x G Al(or_introl Cell));apply Old;unfold key_workspace_end in *;lia.
Qed.
End Qz1349.

Module Qz134a.
Import Qz89f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz132a Qz132d Qz12a4 Qz12a0 Qzea6 Qz131e Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qz12f0 Qz1228 Qz1a2.
Import Qz132e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition account_replay_graph {F}(s:state 64 F)cache roots (upper:word 64) h out sec:Prop:=
exists hp r peer root live kinds,table_address r=cache /\table_address peer=roots /\table_bytes r=20 /\table_bytes peer=20 /\apart_from(instance_segments peer)r /\
truncate_row s hp r /\truncate_row s hp peer /\witness_path_graph_at s h hp out root sec live kinds /\
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\
forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp r w /\table_cell_away hp peer w.
Theorem constructor_opens_account_replay_graph {F}(start en s t:state 64 F)cache roots (upper:word 64) protect site args pc ls rt ret ws hp lo hi:
w2n upper<=w2n cache ->mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi s ->
replay_table_pair cache roots protect s ->reached replay en site s ->calls_here site(strlit "mpt_from_witness")args ->
Qz7e.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
account_replay_graph t cache roots upper h out(n2w 1).
Proof.
intros U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence & row & peer & Ptr & Bound & A & D & Z & Sz & Row & Peer & Apart & _) At Here Enter Run.
destruct(constructor_separates_replay_tables start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & Nodes & Rows).
assert(Low:w2n upper<=w2n fence).
{ rewrite <-A in U;destruct(proj1 Row)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
destruct(reached_replay_constructor_frontier start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h2 & scratch & rr & ll & ks & V & _ & _ & _ & Rise & _).
rewrite Value in V;injection V as <-.
destruct(Rows row Row)as(New & Away);destruct(Rows peer Peer)as(Next & Fresh).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(heap_next h(n2w 16)),row,peer,root,live,kinds;split;[exact A|];split;[exact D|];split;[exact Z|];split;[exact Sz|];split;[exact Apart|];split;[exact New|split;[exact Next|split;[exact Graph|split;[exact Paths|split;[lia|split;[intros n In;specialize(Nodes n In);lia|auto]]]]]].
Qed.
End Qz134a.

Module Qz134b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz124a Qz1330 Qz1331 Qz132f Qz1332 Qz12f0 Qz126c Qz1256 Qz130f Qz891 Qz436 Qz890 Qz12cd Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qze1d Qz89f.
Local Opaque evaluate guest_table.
Import Qz1349 Qz134a.
Definition account_graph_contents {F}(s:state 64 F)cache roots (upper:word 64) h out sec hp r peer root live kinds:Prop:=
table_address r=cache /\table_address peer=roots /\table_bytes r=20 /\table_bytes peer=20 /\apart_from(instance_segments peer)r /\
truncate_row s hp r /\truncate_row s hp peer /\witness_path_graph_at s h hp out root sec live kinds /\
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\
forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp r w /\table_cell_away hp peer w.
Theorem allocated_account_tables_and_value {F}(s t last:state 64 F)cache roots upper h hp out root sec row peer live kinds key a als art val xs body ls rt ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
table_address row=cache ->table_address peer=roots ->table_bytes row=20 ->table_bytes peer=20 ->apart_from(instance_segments peer)row ->truncate_row s hp row ->truncate_row s hp peer ->
w2n (upper:word 64)<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w /\table_cell_away hp peer w) ->
w2n out+32<=w2n cache ->w2n out+32<=w2n roots ->
Qz7e.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->
Qz7e.entry_call bound(strlit "encode_account")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\account_graph_contents last cache roots upper h out sec (heap_next hp(n2w 128))row peer root live kinds /\
exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\setter_value (heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al A B Z Sz AD R Q Base Nodes G Paths Apart Cmin Rmin Alloc Run bound Arg Enter Enc.
destruct(allocated_account_contents s t last cache h hp out root sec row live kinds _ key a als art val xs body ls rt ret C Lim Al A Z R G Paths
(fun w In=>proj1(Apart w In))Cmin Alloc Run Arg Enter Enc)as(Ptr & New & Graph & Zone & Sep & Payload).
destruct(allocated_account_contents s t last roots h hp out root sec peer live kinds _ key a als art val xs body ls rt ret C Lim Al B Sz Q G Paths
(fun w In=>proj2(Apart w In))Rmin Alloc Run Arg Enter Enc)as(_ & Updated & _ & _ & Away & _).
split;[exact Ptr|split;[|exact Payload]].
unfold account_graph_contents;split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Updated|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;exact(conj(Sep w In)(Away w In)).
Qed.
End Qz134b.

Module Qz134c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Import Qz1348 Qz134b Qz134a.
Theorem account_setter_owns_both_rows {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->account_graph_contents s cache roots upper h out sec hp row peer root live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
account_replay_graph t cache roots upper h out sec /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor (A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart) Run.
destruct(account_setter_framed_graph start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin & Words & Fr).
destruct(Fr row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In)))as(New & Left).
destruct(Fr peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In)))as(Peer & Right).
pose proof G as(_ & _ & Room & _).
split.
- exists next,row,peer,r,more,ks;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact End|split;[exact Zone|split;[exact Base|split;[|intros w In;exact(conj(Left w In)(Right w In))]]]]]]]]]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End Qz134c.

Module Qz134d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1292 Qz1293 Qz1333.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition marker(p:prog 64):=match p with
|Seq (Assign Local i (Const n)) (Seq (While _ (DecCall k _ _ _ _)) _)=>bool_decide(k=strlit "s2")
|_=>false end.
Local Definition make(p:prog 64):=match p with
|DecCall key One f _ _=>bool_decide(key=strlit "state_mpt") &&bool_decide(f=strlit "mpt_from_witness")|_=>false end.
Local Definition parent(p:prog 64):=match p with
|Seq l r|If _ l r=>negb(marker l||marker r)
|While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(marker b)
|DecCall _ _ _ _ b=>negb(marker b)||make p
|_=>true end.
Local Example parents_checked:marker account_tail=true /\ marker replay=false /\forallb parent(subs replay)=true /\
List.filter make(subs replay)=[account_constructor].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem account_tail_parent {F}(en caller:state 64 F):
lreach replay en account_tail caller -> exists s,lreach replay en account_constructor s /\lchild account_constructor s account_tail caller.
Proof.
intros Path;remember account_tail as target eqn:T in Path.
destruct parents_checked as(M & Root & Check & Unique).
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
exists s;assert(Good:make p=true).
{ pose proof(proj1(forallb_forall _ _) Check p(lreach_sub _ _ _ _ Prior))as E.
remember account_tail as tgt eqn:Target in Edge;assert(H:marker tgt=true)by congruence.
destruct Edge;cbn[parent]in E;try rewrite H in E;try discriminate;try congruence.
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];congruence].
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];destruct(negb _)in H;congruence].
cbn[negb orb]in E;exact E. }
assert(In:List.In p(List.filter make(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact Good]).
rewrite Unique in In;destruct In as[<-|[]];auto.
Qed.
End Qz134d.

Module Qz134e.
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
Import Qz134d Qz1292 Qz134a Qz12d7 Qz124b Qz4b Qz1269 Qz89f Qz12d4 Qz1327 Qze1d Qz9fd Qz50 Qz436 Qz891 Qz5f2 Qz60f Qzea6 Qz1235 Qz162 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz134a.
Lemma account_replay_graph_frame {F}(s t:state 64 F)cache roots upper h out sec:
state_frame t=state_frame s ->account_replay_graph s cache roots upper h out sec ->account_replay_graph t cache roots upper h out sec.
Proof.
intros Frame(hp & row & peer & root & live & kinds & A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
exists hp,row,peer,root,live,kinds;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(truncate_row_frame s t hp row Frame R)|split;[exact(truncate_row_frame s t hp peer Frame Q)|]]]]]]].
change(witness_path_graph_at(state_frame t)h hp out root sec live kinds /\witness_paths(state_frame t)(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\forall w,replay_trie_cells(state_frame t)h hp root sec live kinds w ->table_cell_away hp row w /\table_cell_away hp peer w).
rewrite Frame;exact(conj G(conj Paths(conj Base(conj Nodes Apart)))).
Qed.
Theorem account_tail_from_constructor_history {F}(start en s:state 64 F)cache roots upper ws lo hi protect:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->lreach replay en account_tail s ->
(forall caller,lreach replay en account_constructor caller ->clock s<clock caller ->replay_registry_interval en ws hi caller /\replay_table_pair cache roots protect caller) ->
exists h out,has_word s(strlit "state_mpt")h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\account_replay_graph s cache roots upper h out(n2w 1).
Proof.
intros M B P S Outer U Floor Space H Lim Fit Hi Ws Layout Visit Hist.
destruct(account_tail_parent en s Visit)as(caller & Earlier & Edge).
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:Qz7e.entry_call caller _ _ ?pc ?ls ?rt, Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
assert(Time:clock t<clock caller)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_locals]in *;lia);
destruct(Hist caller Earlier Time)as(Reg & Pair);
destruct(constructor_opens_account_replay_graph start en caller t cache roots upper protect account_constructor args pc ls rt ret ws cache lo hi
U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair (lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl) Enter Run)as(h & out & -> & Hash & Own) end.
exists h,out;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Hash|apply(account_replay_graph_frame u);[reflexivity|exact Own]]].
Qed.
End Qz134e.

Module Qz134f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Import Qz1348 Qz134b Qz134a.
Import Qz134c Qz128e Qz1250 Qz134e.
Theorem account_setter_call_both_rows {F}(start caller last:state 64 F) args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start(Call kind(strlit "mpt_set")args)caller ->
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
has_word caller(strlit "state_mpt")h ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->account_graph_contents caller cache roots upper h out sec hp row peer root live kinds ->
Qz7e.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
account_replay_graph last cache roots upper h out sec /\forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2 (ep & Arg3 & E3) (el & Arg4 & E4) H Cases Cmin Rmin Contents Enter Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg0)as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg2)as(len & _ & Size & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg3)as(ptr & _ & Ptr & P).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg4)as(value & _ & Len & L).
change(has_word caller(strlit "state_mpt")handle)in Handle;unfold has_word in Handle,H;rewrite H in Handle;injection Handle as <-.
injection Size as <-;rewrite E3 in Ptr;injection Ptr as <-;rewrite E4 in Len;injection Len as <-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
assert(Input:account_graph_contents st cache roots upper h out sec hp row peer root live kinds).
{ unfold account_graph_contents;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(truncate_row_frame caller st hp row eq_refl R)|split;[exact(truncate_row_frame caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(account_setter_owns_both_rows start st last h hp out root sec live kinds vp vn ret cache roots upper row peer M B Sites
(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)) Hm P L K Cases Cmin Rmin Input Run).
Qed.
End Qz134f.

Module Qz1350.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Import Qz1348 Qz134b Qz134a.
Import Qz134c Qz128e Qz1250 Qz134e.
Import Qz134f Qz1292.
Import Qzfb8.
Theorem account_delete_both_rows {F}(start caller last:state 64 F)cache roots upper h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start account_delete_site caller ->
has_word caller(strlit "state_mpt")h ->key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->
account_replay_graph caller cache roots upper h out sec ->evaluate(account_delete_site,caller)=(None,last) ->
account_replay_graph last cache roots upper h out sec /\forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At H C R (hp & row & peer & root & live & kinds & Contents) Run.
destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
set(args:=[Var Local(strlit "state_mpt");Var Local(strlit "addr3");Const(n2w 20);Const(n2w 0);Const(n2w 0)]:list(exp 64)).
destruct(account_setter_call_both_rows start caller fin args pc ls rt ret (Some(None,None)) h hp out root sec live kinds (n2w 0)(n2w 0) cache roots upper row peer M B Sites At eq_refl eq_refl
(ex_intro _ (Const(n2w 0)) (conj eq_refl eq_refl)) (ex_intro _ (Const(n2w 0)) (conj eq_refl eq_refl)) H (or_introl(conj eq_refl eq_refl)) C R Contents Enter Exec)as(Graph & Words).
split;[apply(account_replay_graph_frame fin);[reflexivity|exact Graph]|exact Words].
Qed.
End Qz1350.

Module Qz1351.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12a9 Qz1293 Qz1292 Qz1291 Qz126f Qz126d Qz12b8 Qz162 Qz129e Qz129c Qz129b Qz12aa Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz869 Qzfb8 Qz3a3.
Import Qz12bd Qz12be Qzca Qz6d3 Qz1a2 Qzbff Qz50.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz12bf Qz1350 Qz134e Qz134a Qz436 Qz891 Qz12da.
Theorem account_other_writers {F}(start en s:state 64 F)cache roots upper h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1d.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->
Qz12be.optional_account_frame account_tail s(fun st=>account_replay_graph st cache roots upper h out sec) ->
(forall p,p<>account_table_site ->ProofBatch0064.Qz1292.plain_writer p=true ->normal_region_phrase account_tail s(fun st=>account_replay_graph st cache roots upper h out sec)p) /\
(forall key sh args tail (st u:state 64 F),lreach account_tail s(DecCall key sh(strlit "ws_get_account_optional")args tail)st ->lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)st tail u ->account_replay_graph st cache roots upper h out sec ->account_replay_graph u cache roots upper h out sec).
Proof.
intros M B Sites Outer Visit H Floor FloorR Optional.
assert(Code:code s=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit).
split.
- intros p Different Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.Qz1292.plain_writer(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite ProofBatch0064.Qz12bf.writers in In;destruct In as[<-|[<-|[<-|[]]]].
+ contradiction.
+ assert(Handle:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz1292.account_checked)At);exact H).
exact(proj1(account_delete_both_rows start caller t cache roots upper h out sec M B Sites (reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ (ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Visit At))) Handle Floor FloorR Own Run)).
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
pose proof(lreach_code _ _ _ _ Code At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0064.Qz12bf.cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(function_body guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply assigned_call_clock;exact Run]]]. }
apply(account_replay_graph_frame z);[reflexivity|].
apply(cache_root_state_frame (set_locals ls(dec_clock caller))z val(fun st=>account_replay_graph st cache roots upper h out sec) C).
* intros a b Eq;exact(account_replay_graph_frame a b cache roots upper h out sec Eq).
* intros a b v Reach;exact(Optional a b v(reached_trans _ _ _ _ _ _ R Reach)).
* exact(account_replay_graph_frame caller (set_locals ls(dec_clock caller)) cache roots upper h out sec eq_refl Own).
* exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(lreach_code _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:Qz7e.entry_call _ _ _ _ _ _ |- _ =>pose proof Enter as(vs & _ & Lookup & _)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qz12be.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:Qz7e.entry_call caller _ _ _ _ ?rt |- _ =>
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)
(bound_run key (shape_of val) _ args tail caller _ ls rt Enter))as Inner end.
apply(account_replay_graph_frame u0);[reflexivity|].
exact(Optional _ u0 val Inner H9 (account_replay_graph_frame caller (set_locals ls(dec_clock caller)) cache roots upper h out sec eq_refl Own)).
Qed.
End Qz1351.

Module Qz1352.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1292 Qz1291 Qz126f Qz126d Qz1290 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz60 Qz50 Qz123a Qz1b Qz100e Qz126e Qz1247 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1293.
Definition account_replay_operation p:=account_mutation p || ProofBatch0064.Qz1292.final_root p.
Local Definition children_clear(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(account_replay_operation q))(List.tl(subs p))end.
Local Example marked_children_clear:forallb(fun p=>negb(account_leaf p)||children_clear p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_replay_at_operation {F}(en caller:state 64 F) p (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall q,account_leaf q=true ->normal_region_phrase account_tail en P q) ->
(forall key sh f args tail (st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->
P en ->lreach account_tail en p caller ->account_replay_operation p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(normal_region_at_site account_tail en P account_leaf account_bound Same Atomic Bind p caller (proj1 ProofBatch0064.Qz1292.account_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change (negb(account_leaf q)||children_clear q=true) in Clear;rewrite Leaf in Clear;change (children_clear q=true) in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[children_clear]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(account_replay_operation p)=true)in No;now rewrite Mut in No.
Qed.
End Qz1352.

Module Qz1353.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Theorem account_insert_joint_graph {F}(start s t:state 64 F)cache h hp out root sec row live kinds vp vn ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
table_address row=cache ->table_bytes row=20 ->truncate_row s hp row ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
key_workspace_end out<=w2n cache ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
owned_cache_graph t cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L K PN LN Value Addr Size Row G Paths Away Early Run.
pose proof G as(Heap & _ & Room & _).
destruct(positive_setter_path_origins start s t h hp out root sec live kinds vp vn (w2n h+16)ret M B At H P L PN LN Value G ltac:(lia) Room Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin).
destruct(positive_account_setter_words start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths K Run)
as(top & Last & AlEnd & Space & Words).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Last,Final;rewrite Final in Last;injection Last as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists next,row,r,more,ks;split;[exact Addr|split;[exact Size|split;[|split;[exact End|split;[exact Zone|]]]]].
- apply(replay_cache_segment_frame s t hp row next Row (proj1 Grow) D Byte).
intros b n w Seg C;destruct(replay_segment_interval s hp row b n w(proj1 Row)Seg C)as(Low & High).
assert(Off:~replay_trie_cells s h hp root sec live kinds w)by(intro It;exact(cache_segment_excludes_packet hp row w b n(Away w It)Seg C)).
apply Words;[rewrite Addr in Low;lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(cache_segment_outside_live s h hp root sec live kinds row b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Seg|exact C]].
- apply(insertion_cache_cells s t h hp next out root r sec live kinds more ks row hp (proj1 Row) ltac:(pose proof G as(_ & _ & Hroom & Floor & _);unfold key_workspace_end in Floor;change(w2n sponge_frontier)with 2701132496 in Floor;lia) (N.le_refl _) ltac:(lia) AlEnd End Grow Origin Away).
Qed.
End Qz1353.

Module Qz1354.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1353 Qz128e Qz128f Qz132f Qz1349 Qz1332 Qz126f Qz1291 Qzfb8 Qz1281 Qz1269 Qz89f Qz124a Qz1327 Qz12d4.
Import Qz124b Qz90e Qz886 Qz1330.
Theorem account_insert_call_joint {F}(start caller last:state 64 F)cache h hp out root sec row live kinds addr buf len vp bytes:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(account_insert_site addr buf len)caller ->
has_word caller(strlit "state_mpt")h ->has_word caller buf vp ->has_word caller len(n2w bytes) ->
1<=bytes<=110 ->setter_value hp h kinds live vp(n2w bytes) ->
table_address row=cache ->table_bytes row=20 ->truncate_row caller hp row ->
witness_path_graph_at caller h hp out root sec live kinds ->witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
(forall w,replay_trie_cells caller h hp root sec live kinds w ->table_cell_away hp row w) ->
key_workspace_end out<=w2n cache ->evaluate(account_insert_site addr buf len,caller)=(None,last) ->
owned_cache_graph last cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L Bound Value Addr SizeR Row Graph Paths Apart Early Exec.
destruct(call_none _ _ _ _ Exec)as(body & ls & rt & ret & fin & Enter & Run & ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64))in *.
set(vn:=n2w bytes:word 64)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)(strlit "state_mpt")=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl eq_refl)
as(klen & _ & Ev & K).
change(Some(ValWord(n2w 20))=Some(ValWord klen))in Ev;injection Ev as <-.
destruct(positive_setter_extent hp h kinds live vp bytes ltac:(change(dimword 64)with 18446744073709551616;lia) Value)as(Pnz & Lnz & Ext).
set(entry:=set_locals ls(dec_clock caller)).
assert(R:truncate_row entry hp row)by(exact(truncate_row_frame caller entry hp row eq_refl Row)).
apply(owned_cache_graph_frame fin);[reflexivity|].
exact(account_insert_joint_graph start entry fin cache h hp out root sec row live kinds vp vn ret M B
(reached_child _ _ _ _ _ _ At(called_run (Some(None,None)) _ args caller _ ls rt Enter))
Hm Vp Vn K Pnz Lnz Value Addr SizeR R Graph Paths Apart Early Run).
Qed.
End Qz1354.

Module Qz1355.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1354 Qz124a Qz1349 Qz1332 Qz132f Qz1291 Qz126f Qz1333 Qz1292 Qz1293 Qz126d Qz101c Qz93e Qz5f2 Qz60f Qz436 Qz891 Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qze1d Qz89f Qz5e3 Qz43b Qz43c Qz434 Qz100e.
Import Qz134f Qz134b Qz134a Qz134e Qz128f Qz869.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qzfb8.
Theorem normal_account_tables_insert {F}(start en s t:state 64 F)cache roots upper h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
lreach replay en(account_encoding_block addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
key_workspace_end out<=w2n cache ->w2n cache<=w2n roots ->account_replay_graph s cache roots upper h out sec ->
has_word s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(account_encoding_block addr buf len xs,s)=(None,t) ->account_replay_graph t cache roots upper h out sec.
Proof.
intros M B Sites En At Operand Early Order(hp & row & peer & root & live & kinds & Addr & Ad2 & Size & Sz2 & Sep & Row & Peer & G & Paths & Base & Nodes & Apart) Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qz1291.binding_actual _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0064.Qz1291.binding_actual _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s (account_encoding_block addr buf len xs) M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(allocated_account_tables_and_value s mid z cache roots upper h hp out root sec row peer live kinds buf a als art ptr xs b bls brt rv
(path_code _ _ (proj1 M) _ _ Actual) Lim Al Addr Ad2 Size Sz2 Sep Row Peer Base Nodes G Paths Apart ltac:(unfold key_workspace_end in Early;lia) ltac:(unfold key_workspace_end in Early;lia) Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:has_word caller(strlit "state_mpt")h /\has_word caller buf hp /\has_word caller len(n2w bytes)).
{ unfold caller,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
destruct(call_none _ _ _ _ SetRun)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64)).
destruct(positive_setter_extent (heap_next hp(n2w 128)) h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia) Value)as(Pnz & Lnz & Ext).
destruct Ready as(A & D & Z & Sz & AD & R & Q & Graph & Zone & Low & Ns & Away).
assert(Input:account_graph_contents caller cache roots upper h out sec (heap_next hp(n2w 128)) row peer root live kinds).
{ unfold account_graph_contents;repeat first [exact A|exact D|exact Z|exact Sz|exact AD|exact(truncate_row_frame z caller _ _ eq_refl R)|exact(truncate_row_frame z caller _ _ eq_refl Q)|exact Graph|exact Zone|exact Low|exact Ns|exact Away|split]. }
apply(account_replay_graph_frame fin);[reflexivity|].
exact(proj1(account_setter_call_both_rows start caller fin args pc ls rt ret (Some(None,None)) h (heap_next hp(n2w 128)) out root sec live kinds hp (n2w bytes) cache roots upper row peer M B Sites
(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Site)) eq_refl eq_refl (ex_intro _ _ (conj eq_refl Ap)) (ex_intro _ _ (conj eq_refl An)) Ah (or_intror(conj Pnz(conj Lnz Value))) Early ltac:(lia) Input Enter Exec)).
Qed.
End Qz1355.

Module Qz1356.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1329 Qz132f Qz12d4 Qz1327 Qz126a Qz1228 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f.
Import Classical.
Import Qz8d4.
Local Opaque evaluate.
Import Qz1330 Qz134a Qz89f.
Theorem account_graph_frame_writes {F}(s t:state 64 F)cache roots (upper:word 64) h hp next out root sec row peer live kinds p res:
table_address row=cache ->table_address peer=roots ->table_bytes row=20 ->table_bytes peer=20 ->apart_from(instance_segments peer)row ->truncate_row s hp row ->truncate_row s hp peer ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
w2n upper<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a /\table_cell_away hp peer a) ->
heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall r,r=row \/r=peer ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->memory t a=memory s a) ->
account_replay_graph t cache roots upper h out sec.
Proof.
intros A B Z Sz ApartTables Row Peer G Paths Base Floor Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Not;destruct(classic(replay_trie_cells s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists next,row,peer,root,live,kinds;split;[exact A|];split;[exact B|];split;[exact Z|];split;[exact Sz|];split;[exact ApartTables|];split;[exact(replay_cache_segment_frame s t hp row next Row Grow D Byte (Tables row(or_introl eq_refl)))|split;[exact(replay_cache_segment_frame s t hp peer next Peer Grow D Byte (Tables peer(or_intror eq_refl)))|split;[exact End|split;[|split;[exact Base|split;[exact Floor|]]]]]].
- exact(frame_path_region s t h hp next out root sec live kinds _ writes Blocks Paths Change Nodes End).
- intros a In;destruct(Apart a(same_graph_cells s t h hp next root sec live kinds Blocks (fun a N=>Words a(or_introl N)) a In))as(R & Q).
split;apply(away_cell_later hp next);assumption.
Qed.
End Qz1356.

Module Qz1357.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1330 Qz132f Qz12d4 Qz1327 Qz12f0 Qz12c4 Qz12d3 Qz12d2 Qz12be Qzea6 Qzbff Qz97e Qz2f0 Qz5f2 Qz60f Qz436 Qz891 Qz1ad Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f Qz12c6 Qz890 Qz2a5 Qz2f5 ProtectedGlobal.
Import Qz1331 Qz134a Qz1356.
Theorem optional_account_both_tables {F}(start s t:state 64 F)cache roots upper h out sec ret:
w2n cache<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start optional_account_body s ->w2n sponge_frontier<=w2n cache ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
account_replay_graph s cache roots upper h out sec ->evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->
account_replay_graph t cache roots upper h out sec.
Proof.
intros Order M B Constants P S At Floor Scratch(hp & row & peer & root & live & kinds & Addr & PeerAddr & Size & Sz & AD & Row & Peer & G & Paths & Base & Nodes & Apart) Run.
destruct(optional_entry_heap start s M B At)as(old & Ptr & _ & Lim & Al).
pose proof(proj1 G)as H;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(key_workspace_end out)).
assert(Sp:w2n sponge_frontier<=lo)by(unfold lo,key_workspace_end;lia).
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(optional_scratch_order start s M B At out (proj1(proj2 G)) p Found);pose proof(Scratch p Found);unfold lo,key_workspace_end;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_ & _ & Room & Low & _);unfold lo;lia).
destruct(scoped_optional_account_frame_on_return true start s t hp lo 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top & Last & Grow & _) & Words).
eapply(account_graph_frame_writes s t cache roots upper h hp top out root sec row peer live kinds optional_account_body _ Addr PeerAddr Size Sz AD Row Peer G Paths Base Nodes Apart Last Grow);
[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(optional_account_body,s)(path_code _ _ (proj1 M) _ _ At)eq_refl _ _ Run)|exact Run| |].
- intros r [->| ->] b n a Seg Cell;[destruct(replay_segment_interval s hp row b n a(proj1 Row)Seg Cell)|destruct(replay_segment_interval s hp peer b n a(proj1 Peer)Seg Cell)];apply Words;unfold lo;rewrite ?Addr,?PeerAddr in *;lia.
- intros a In;destruct(graph_word_range s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End Qz1357.

Module Qz1358.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz100d Qz7e Qz465 Qz6f Qz50 Qz3c Qz1b.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1290.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,state_frame t=state_frame s ->clock t<=clock s ->P s ->P t.
Local Abbreviation phrase := (normal_region_phrase root en P).
Hypothesis atomic:forall p,leaf p=true ->phrase p.
Hypothesis binding:forall key sh f args tail (s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->phrase b ->phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(byte_flow_sound b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s (dec_clock s) eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem clocked_region_sound p:normal_region_check leaf bound p=true ->phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _ (Dec _ ?sh _ _) _=>assert(Shape:sh=shape_of v) end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u (leave_local st u _) eq_refl (N.le_refl _) (IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st (set_var _ v st) eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(seq_done _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _ (lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _ (lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(same v (leave_local st v _) eq_refl (N.le_refl _) (IHp B _ _ (lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem clocked_region_at_site q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s (set_var x val s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(clocked_region_sound p (proj1 Safe) s u(lrs _ _ _ _ _ _ At(l_seql p q s)) Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(clocked_region_sound p Body (dec_clock s) u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)H2).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qz1358.

Module Qz1359.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1292 Qz1291 Qz126f Qz126d Qz1290 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz60 Qz50 Qz123a Qz1b Qz100e Qz126e Qz1247 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1293.
Import Qz1352 Qz1358.
Theorem clocked_account_operation {F}(en caller:state 64 F) p (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->clock b<=clock a ->P a ->P b) ->
(forall q,account_leaf q=true ->normal_region_phrase account_tail en P q) ->
(forall key sh f args tail (st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->
P en ->lreach account_tail en p caller ->account_replay_operation p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(clocked_region_at_site account_tail en P account_leaf account_bound Same Atomic Bind p caller (proj1 ProofBatch0064.Qz1292.account_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)Qz1352.marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change (negb(account_leaf q)||Qz1352.children_clear q=true) in Clear;rewrite Leaf in Clear;change (Qz1352.children_clear q=true) in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[Qz1352.children_clear]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(account_replay_operation p)=true)in No;now rewrite Mut in No.
Qed.
End Qz1359.

Module Qz135a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz183 Qz63 Qz4b Qz162 Qz9fa Qz9f7 Qzd6c Qz186 Qz17c Qzdb Qz9fd Qz12f0 Qz67b.
Open Scope N_scope.
Local Lemma table_number_bounds a b c d h :
a+(2*b+1)*(8*c)<=d -> d<h -> 8*c<h.
Proof. nia. Qed.
Local Lemma capacity_fits x y h: x+(2*y+1)*8<=h ->2*y<=h.
Proof. lia. Qed.
Local Lemma table_number_eq x y m:x<m ->y<m ->x mod m=y mod m ->x=y.
Proof. intros L R;rewrite(N.mod_small x m L),(N.mod_small y m R);auto. Qed.
Lemma ready_instance_unique {F}(s:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready s top old ->table_address r=table_address old ->r=old.
Proof.
destruct r as[addr size lanes [keys nodes ord half]],old as[addr' size' lanes' [keys' nodes' ord' half']].
intros (_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & (_ & _ & Kn & _ & Fits & Sz & Str & Ks & Ns & _ & Ord) & Header & _)
(_ & _ & _ & _ & _ & _ & _ & Prior & pos' & nx' & live' & slots' & (_ & _ & Kn' & _ & Fits' & Sz' & Str' & Ks' & Ns' & _ & Ord') & Header' & _) Eq.
cbn in Eq;subst addr'.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(Header' 80 _ ltac:(right;right;left;reflexivity)))as Cap'.
unfold leaf_table_slot in *;destruct Sz as(_ & Wsz),Sz' as(_ & Wsz'),Str as(_ & Wstr),Str' as(_ & Wstr'),Ks as(_ & K),Ks' as(_ & K'),Ns as(_ & Nw),Ns' as(_ & Nw'),Ord as(_ & O),Ord' as(_ & O').
cbn[table_address table_bytes table_lanes table_arrays_at array_keys array_nodes array_order]in *.
rewrite Wsz in Wsz';rewrite Wstr in Wstr';rewrite K in K';rewrite Nw in Nw';rewrite O in O';rewrite Cap in Cap'.
injection Wsz' as Size;injection Wstr' as Stride;injection Cap' as Capacity;injection K' as <-;injection Nw' as <-;injection O' as <-.
unfold array_capacity,Qz9fd.table_stride in *;cbn[array_half table_arrays_at table_lanes]in *.
pose proof(w2n_lt hp);pose proof(w2n_lt top);pose proof(w2n_lt nodes).
assert(L1:8*lanes<dimword 64)by(exact(table_number_bounds _ _ _ _ _ Kn (w2n_lt nodes))).
assert(L2:8*lanes'<dimword 64)by(exact(table_number_bounds _ _ _ _ _ Kn' (w2n_lt nodes))).
pose proof(capacity_fits _ _ _ End)as Cap1;pose proof(capacity_fits _ _ _ Prior)as Cap2.
assert(Ehalf:2*half=2*half')by(apply(table_number_eq _ _ (dimword 64));[exact(N.le_lt_trans _ _ _ Cap1(w2n_lt hp))|exact(N.le_lt_trans _ _ _ Cap2(w2n_lt top))|exact Capacity]).
assert(Estride:8*lanes=8*lanes')by(exact(table_number_eq _ _ _ L1 L2 Stride)).
assert(Esize:size=size')by(exact(table_number_eq _ _ _ (N.le_lt_trans _ _ _ Fits L1)(N.le_lt_trans _ _ _ Fits' L2) Size)).
assert(Eh:half=half')by(clear -Ehalf;lia);assert(El:lanes=lanes')by(clear -Estride;lia);now rewrite Eh,El,Esize.
Qed.
End Qz135a.

Module Qz135b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1329 Qz1330 Qz1331 Qz132f Qz12d4 Qz1327 Qz126a Qz1228 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f Qz5e3 Qz43b Qz43c Qz101c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz134a Qz135a Qze56.
Theorem account_cache_set_both_rows {F}(s t:state 64 F)cache roots upper h out sec key value ret hp:
account_replay_graph s cache roots upper h out sec ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n key+20+7<=w2n cache ->mapped s ->has_word s(strlit "t")cache ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_replay_graph t cache roots upper h out sec.
Proof.
intros(top & row & peer & root & live & kinds & A & B & Z & Sz & ApartTables & R & Q & G & Paths & Base & Nodes & Apart) Hp Al Lim Fit M T K V Run.
pose proof(proj1 G)as P;unfold heap_ptr_at in Hp,P;rewrite P in Hp;injection Hp as <-.
assert(KeyBound:w2n key+table_bytes row+7<=w2n(table_address row))by(now rewrite Z,A).
assert(Ht:has_word s(strlit "t")(table_address row))by(now rewrite A).
destruct(cache_update_with_graph s t h top out root sec live kinds row key value ret _ G Paths R Al Lim KeyBound M Ht K V (fun a In=>proj1(Apart a In))Run)
as(next & fresh & Ptr & Grow & Addr & Size & New & Graph & Zone & Sep).
destruct(older_set_with_peer s t top row peer key value ret R Q ApartTables P Al Lim KeyBound M Ht K V Run)as(Preserved & _).
pose proof(cache_heap_advance _ top next _ Preserved (proj1 Grow))as Peer.
assert(Both:replay_table_pair cache roots (fun _=>False)s).
{ exists top,row,peer;split;[exact P|split;[exact Lim|split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact R|split;[exact Q|split;[exact ApartTables|tauto]]]]]]]]]. }
destruct(replay_pair_set s t cache roots _ key value ret Both ltac:(intros z Pz;unfold heap_ptr_at in Pz;rewrite P in Pz;injection Pz as <-;exact Al)Fit M T K V Run)
as((stop & r & q & Hstop & _ & Ar & D & _ & _ & Rr & Qq & AD & _) & _).
pose proof(ready_instance_unique t next stop fresh r (proj1 New)(proj1 Rr)ltac:(congruence))as <-.
pose proof(ready_instance_unique t next stop peer q (proj1 Peer)(proj1 Qq)ltac:(congruence))as <-.
exists next,fresh,peer,root,live,kinds;split;[congruence|split;[exact B|split;[congruence|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;split;[exact(Sep w In)|]. apply(away_cell_later top next peer w(proj1 Grow)).
enough(Prev:replay_trie_cells s h top root sec live kinds w)by(exact(proj2(Apart w Prev))).
refine(same_graph_cells s t h top next root sec live kinds _ _ w In);[exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2 G)))))))|].
intros a Cell;apply(set_preserves_away_cell s t top row key value ret a (proj1 R) P Lim M Ht K V Run);exact(proj1(Apart a(or_introl Cell))).
Qed.
End Qz135b.

Module Qz135c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1329 Qz1330 Qz1331 Qz132f Qz12d4 Qz1327 Qz126a Qz1228 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz89f Qz5e3 Qz43b Qz43c Qz101c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz134a Qz134e Qz135b.
Theorem account_cache_update_both_rows_history {F}(start en caller t:state 64 F)cache roots upper h out sec pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en account_table_site caller ->has_word caller(strlit "cache")cache ->(forall x,lreach replay en account_cache_item x ->clock caller<=clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
account_replay_graph caller cache roots upper h out sec ->
Qz7e.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->account_replay_graph t cache roots upper h out sec.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0064.Qz12d5.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller account_table_site M B eq_refl Site)as(top & Ptr & _ & Lim & Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in *.
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Ms)Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(tab & -> & E & T).
change(has_word caller(strlit "cache")tab)in E;unfold has_word in E,Tab;rewrite Tab in E;injection E as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 1%nat _ _ (proj1 Ms)Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ (proj1 Ms)Enter ProofBatch0064.Qz12d5.table_decl eq_refl eq_refl)as(value & _ & _ & V).
pose proof(account_cache_item_key_history en caller cache key(path_mapped _ _ _ _ M Outer)At Ev Items)as Fit.
set(z:=set_locals ls(dec_clock caller))in *.
apply(account_cache_set_both_rows z t cache roots upper h out sec key value ret top);[exact(account_replay_graph_frame caller z cache roots upper h out sec eq_refl Prior)|exact Ptr|exact Al|exact Lim|exact Fit|exact Ms|exact T|exact K|exact V|exact Run].
Qed.
End Qz135c.

Module Qz135d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1291 Qz126f Qz126d Qz1290 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz60 Qz50 Qz123a Qz1b Qz100e Qz126e Qz1247 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1292 Qz1351 Qz1352 Qz134a Qz134e Qz1355 Qz12bf Qz1357 Qzfb8 Qz12da Qz12be Qz869 Qz5f2 Qz60f Qz436 Qz891 Qz97e Qz2f0 Qz890 Qzbff Qz1232.
Import Qz89f.
Import Qz1359 Qz135c Qz12c2 Qz9fd Qz31c.
Import Qzd6c.
Theorem account_operation_from_prior_items {F}(start en s caller:state 64 F)cache roots upper h out sec p:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->
reached Qz1d.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->has_word s(strlit "cache")cache ->
key_workspace_end out<=w2n cache ->w2n cache<=w2n roots ->w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->account_replay_graph s cache roots upper h out sec ->lreach account_tail s p caller -> account_replay_operation p=true ->account_replay_graph caller cache roots upper h out sec.
Proof.
intros M B Sites Constants P S Outer Visit Handle Cache Floor Order Sp Nib Items Init Path Mark.
assert(Table:forall a b,lreach account_tail s account_table_site a ->account_replay_graph a cache roots upper h out sec ->evaluate(account_table_site,a)=(None,b) ->clock caller<=clock b ->account_replay_graph b cache roots upper h out sec).
{ intros a b At Own Run EndTime;destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
assert(Tab:has_word a(strlit "cache")cache)by(unfold has_word;rewrite(lreach_lkeep (strlit "cache") account_tail s _ a ltac:(vm_compute;reflexivity)At);exact Cache).
assert(Before:clock caller<clock a)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Exec);cbn[set_locals dec_clock clock set_clock]in *;lia).
apply(account_replay_graph_frame fin);[reflexivity|exact(account_cache_update_both_rows_history start en a fin cache roots upper h out sec pc ls rt ret M B Outer (ProofBatch0064.Qz1292.compose _ _ _ _ _ _ Visit At)Tab (fun x AtX Time=>Items x AtX ltac:(lia)) Own Enter Exec)]. }
assert(Opt:Qz12be.optional_account_frame account_tail s(fun st=>account_replay_graph st cache roots upper h out sec)).
{ intros a b ret At Exec Own;exact(optional_account_both_tables start a b cache roots upper h out sec ret Order M B Constants P S (reached_trans _ _ _ _ _ _ Outer(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) At))Sp Nib Own Exec). }
destruct(account_other_writers start en s cache roots upper h out sec M B Sites Outer Visit Handle Floor ltac:(lia)Opt)as(Plain & Optional).
set(OwnAt:=fun st:state 64 F=>clock caller<=clock st ->account_replay_graph st cache roots upper h out sec).
enough(Done:OwnAt caller)by(exact(Done(N.le_refl _))).
eapply(clocked_account_operation s caller p OwnAt);[intros a b E Time Before Active;apply(account_replay_graph_frame a);[exact E|apply Before;lia]| | |intros _;exact Init|exact Path|exact Mark].
- intros q Leaf st t At Before Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;pose proof(Before ltac:(lia))as Own;rename p into target;rename q into p.
destruct(account_alloc p)eqn:Alloc.
{ assert(H:has_word st(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz1292.account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter account_alloc(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(ProofBatch0064.Qz1292.compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in (List.filter account_alloc(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(normal_account_tables_insert start en st t);[exact M|exact B|exact Sites|exact Outer|exact Actual|reflexivity|exact Floor|exact Order|exact Own|exact H|discriminate|discriminate|discriminate|exact Run].
}
destruct(ProofBatch0064.Qz1292.plain_writer p)eqn:W.
{ destruct(classical_dec(p=account_table_site))as[->|Diff];[exact(Table st t At Own Run Time)|exact(Plain p Diff W _ _ At Own Run)]. }
destruct(ProofBatch0064.Qz1292.final_root p)eqn:End.
{ destruct p;cbn[ProofBatch0064.Qz1292.final_root]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;
destruct(seq_done _ _ _ _ Run)as(u & _ & Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
+ destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);apply(account_replay_graph_frame st);[reflexivity|exact Own].
- intros key sh f args tail st u Check At Edge Before Time;pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ (lr0 _ _) Edge)))as Le;pose proof(Before ltac:(lia))as Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qz123a.replay_readers_sound f Read vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(account_replay_graph_frame st _ cache roots upper h out sec);[exact Eq|exact Own].
Qed.
End Qz135d.

Module Qz135e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1293 Qz1292 Qz1291 Qz126e Qz1247 Qz100e Qz129e Qz129c Qz129b Qz129d Qz1281 Qz12a8 Qzea6 Qz1235 Qz5f2 Qz60f Qz436 Qz162 Qz4b Qz124b Qz1269 Qz89f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz1.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Import Qz1352 Qz12da.
Definition account_digest_site:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")].
Local Definition digest_mark(p:prog 64):=match p with
|Call _ f [Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "state_mpt") &&bool_decide(arg=strlit "out")|_=>false end.
Local Definition marker:=Eval vm_compute in List.hd Skip(List.filter ProofBatch0064.Qz1292.final_root(subs account_tail)).
Local Example account_digest_sites:
inside_mark constructor_mark digest_mark replay=true /\List.filter constructor_mark(subs replay)=[account_constructor] /\
inside_mark ProofBatch0064.Qz1292.final_root digest_mark account_tail=true /\List.filter ProofBatch0064.Qz1292.final_root(subs account_tail)=[marker].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem account_digest_reached_operation {F}(en caller:state 64 F):
lreach replay en account_digest_site caller ->exists s,lreach replay en account_tail s /\lreach account_tail s marker caller /\account_replay_operation marker=true.
Proof.
intros At;destruct account_digest_sites as(C & Cs & R & Rs).
destruct(lexical_enclosing_site constructor_mark digest_mark replay en caller account_digest_site C At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Cs in In;destruct In as[<-|[]].
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lreach(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before account_digest_site caller)in Path;
destruct(lreach_first _ _ _ _ Path)as[(D & _)|(next & u & Edge & Tail)];[discriminate D|].
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
destruct(lexical_enclosing_site ProofBatch0064.Qz1292.final_root digest_mark account_tail _ caller account_digest_site R Tail eq_refl)as(q & atroot & Mark & Seen & Route).
assert(In:List.In q(List.filter ProofBatch0064.Qz1292.final_root(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Seen)|exact Mark]).
rewrite Rs in In;destruct In as[<-|[]].
let last:=eval vm_compute in (match marker with Seq _ p=>p|_=>Skip end)in change(lreach(Seq account_digest_site last)atroot account_digest_site caller)in Route.
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Direct|(mid & _ & Bad)]];[discriminate Bad| |].
2:{ destruct(lreach_first _ _ _ _ Bad)as[(Eq & _)|(next & v & E & _)];[discriminate Eq|inversion E]. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(next & v & E & _)];[|inversion E].
eexists;split;[eapply lrs;[exact Visit|exact Edge]|split;[exact Seen|reflexivity]].
Qed.
End Qz135e.

Module Qz135f.
Import Qz89f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz132a Qz132d Qz12a4 Qz12a0 Qzea6 Qz131e Qz436 Qz891 Qz5f2 Qz60f Qz1281 Qz1269 Qz90e Qz124b Qz12d4 Qz1327 Qz12f0 Qz1228 Qz1a2.
Import Qz132e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz134a Qz135a.
Local Example root_decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem account_digest_opens_rows {F}(en caller:state 64 F)cache roots upper h out args ls rt:
mapped en ->lreach replay en (Call(Some(None,None))(strlit "mpt_root")args)caller ->
args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] ->
has_word caller(strlit "new_roots")roots ->has_word caller(strlit "state_mpt")h ->
account_replay_graph caller cache roots upper h out(n2w 1) ->
Qz7e.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists hp root live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root(n2w 1)live kinds w ->table_cell_away hp row w.
Proof.
intros M At -> Rs H (hp & r & peer & root & live & kinds & A & D & _ & _ & _ & R & Q & G & Paths & Base & Nodes & Apart) Enter body.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(has_word caller(strlit "state_mpt")w)in Ev;unfold has_word in Ev,H;rewrite H in Ev;injection Ev as <-.
exists hp,root,live,kinds;split;[exact Arg|split;[exact G|split;[exact Nodes|]]].
intros row Row Cases x In;pose proof(truncate_row_frame body caller hp row eq_refl Row)as CallerRow.
destruct(Apart x In)as(ForR & ForQ);destruct Cases as[Addr|Local].
- rewrite(ready_instance_unique caller hp hp row r (proj1 CallerRow)(proj1 R)ltac:(congruence));exact ForR.
- unfold has_word in Rs,Local;rewrite Rs in Local;injection Local as Addr.
rewrite(ready_instance_unique caller hp hp row peer(proj1 CallerRow)(proj1 Q)ltac:(congruence));exact ForQ.
Qed.
End Qz135f.

Module Qz1360.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1291 Qz126f Qz126d Qz1290 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz60 Qz50 Qz123a Qz1b Qz100e Qz126e Qz1247 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1292 Qz1351 Qz1352 Qz134a Qz134e Qz1355 Qz12bf Qz1357 Qzfb8 Qz12da Qz12be Qz869 Qz5f2 Qz60f Qz436 Qz891 Qz97e Qz2f0 Qz890 Qzbff Qz1232.
Import Qz89f.
Import Qz1359 Qz135c Qz12c2 Qz9fd Qz31c.
Import Qz135d Qz135e Qz135f Qz12d7 Qz1235 Qzea6 Qz162 Qz1327 Qz12d4 Qz12f0 Qz124b Qz4b Qz1269 Qze1d.
Import Qzd6c.
Import Qz2ff.
Import Qz12a9 Qz1293.
Theorem account_mutation_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect p:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->reached Qz1d.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en p caller ->account_mutation p=true ->
exists h out,has_word caller(strlit "state_mpt")h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\account_replay_graph caller cache roots upper h out(n2w 1).
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Scratch Order Nib Items History At Mut.
destruct(lexical_enclosing_site ProofBatch0064.Qz12a9.constructor_mark account_mutation replay en caller p (proj1 ProofBatch0064.Qz12a9.account_region) At Mut)as(q & before & Is & Make & Route).
assert(In:List.In q(List.filter ProofBatch0064.Qz12a9.constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj2 ProofBatch0064.Qz12a9.account_region)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Route)as[(Eq & _)|(next & s & Edge & Path)];[subst p;discriminate Mut|].
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before next s)in Edge.
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
pose proof(lrs _ _ _ _ _ _ Make Edge)as Visit.
assert(Mark:account_replay_operation p=true)by(unfold account_replay_operation;rewrite Mut;reflexivity).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path))as Time.
destruct(account_tail_from_constructor_history start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(account_operation_from_prior_items start en s caller cache roots upper h out(n2w 1) _ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz1292.account_checked)Path);exact Handle).
exists h,out;exact(conj H(conj Hash Done)).
Qed.
End Qz1360.

Module Qz1361.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Import Qz1348 Qz134b Qz134a.
Import Qz1316 Qz135a.
Theorem account_setter_resident_frame {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->account_graph_contents s cache roots upper h out sec hp row peer root live kinds ->
bounded_replay_tables cache roots protect bound s ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
bounded_replay_tables cache roots protect bound t /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor (A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart) Tables Run.
destruct(account_setter_framed_graph start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin & Words & Fr).
pose proof G as(_ & _ & Room & _).
split.
- destruct Tables as(Alloc & Owned);split.
+ destruct Alloc as(top & Top & Fit & Cap);pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
destruct(reached_setter_return_heap start s t ret M B At Run)as(final & Last & _ & Limit & Al).
pose proof(proj1 End)as Hnext;unfold heap_ptr_at in Hnext,Last;rewrite Hnext in Last;injection Last as <-.
exists next;split;[exact Hnext|split;[exact(N.le_trans _ _ _ Fit(proj1 Grow))|exact Limit]].
+ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _);apply(resident_tables_frame _ _ _ _ s t Owned Dom Byte).
intros r0 R0 Choices b n w Seg C.
assert(Keep:forall rr,truncate_row s hp rr ->key_workspace_end out<=w2n(table_address rr) ->
(forall x,replay_trie_cells s h hp root sec live kinds x ->table_cell_away hp rr x) ->instance_segments rr b n ->memory t w=memory s w).
{ intros rr Rr Early Away Segment;destruct(replay_segment_interval s hp rr b n w(proj1 Rr)Segment C)as(Low & High).
assert(Off:~replay_trie_cells s h hp root sec live kinds w)by(intro It;exact(cache_segment_excludes_packet hp rr w b n(Away w It)Segment C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(cache_segment_outside_live s h hp root sec live kinds rr b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Segment|exact C]]. }
destruct Choices as[Eq|Eq].
* rewrite(ready_instance_unique s bound hp r0 row(proj1 R0)(proj1 R)ltac:(congruence))in Seg.
exact(Keep row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In))Seg).
* rewrite(ready_instance_unique s bound hp r0 peer(proj1 R0)(proj1 Q)ltac:(congruence))in Seg.
exact(Keep peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In))Seg).
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End Qz1361.

Module Qz1362.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qz1281 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Import Qz1348 Qz134b Qz134a.
Import Qz134c Qz128e Qz1250 Qz134e.
Import Qz1361 Qz1316.
Theorem account_setter_call_preserves_resident {F}(start caller last:state 64 F) args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer bound protect:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start(Call kind(strlit "mpt_set")args)caller ->
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
has_word caller(strlit "state_mpt")h ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->account_graph_contents caller cache roots upper h out sec hp row peer root live kinds ->
bounded_replay_tables cache roots protect bound caller ->Qz7e.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
bounded_replay_tables cache roots protect bound last /\forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2 (ep & Arg3 & E3) (el & Arg4 & E4) H Cases Cmin Rmin Contents Tables Enter Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg0)as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg2)as(len & _ & Size & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg3)as(ptr & _ & Ptr & P).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qz128e.setter_decl eq_refl Arg4)as(value & _ & Len & L).
change(has_word caller(strlit "state_mpt")handle)in Handle;unfold has_word in Handle,H;rewrite H in Handle;injection Handle as <-.
injection Size as <-;rewrite E3 in Ptr;injection Ptr as <-;rewrite E4 in Len;injection Len as <-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
assert(Input:account_graph_contents st cache roots upper h out sec hp row peer root live kinds).
{ unfold account_graph_contents;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(truncate_row_frame caller st hp row eq_refl R)|split;[exact(truncate_row_frame caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(account_setter_resident_frame start st last h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect M B Sites
(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)) Hm P L K Cases Cmin Rmin Input (bounded_tables_frame cache roots protect bound caller st eq_refl Tables) Run).
Qed.
End Qz1362.

Module Qz1363.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz126d Qz126c Qz124a Qz124b Qz4b Qz1 Qz162 Qz7e Qz100d Qz1247 Qz100e Qzfb8 Qz126e Qz1d Qz1a3 Qz31f Qz5e3 Qz43b Qz434 Qz43c Qz17 Qz5 Qz3 Qz19d.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with
|Call _ f [Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt")
|_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz89f.
Import Qz126f Qz134a Qz134b Qz132f Qze1d Qz1327 Qz12d4 Qz12f0 Qz1269 Qz90e.
Theorem reached_account_insert_contents {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s /\account_alloc(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)=true /\clock caller<clock s /\heap_ptr_at s hp /\
forall cache roots upper h out sec,has_word s(strlit "state_mpt")h ->key_workspace_end out<=w2n cache ->w2n cache<=w2n roots ->account_replay_graph s cache roots upper h out sec ->
exists bytes row peer root live kinds,1<=bytes<=110 /\has_word caller buf hp /\has_word caller len(n2w bytes) /\has_word caller(strlit "state_mpt")h /\
account_graph_contents caller cache roots upper h out sec(heap_next hp(n2w 128))row peer root live kinds /\setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(lexical_enclosing_site encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)
as(q & u & Mark & At & Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in (List.filter encoder_mark(subs replay)) in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:
destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(next & st & Edge & Tail)];try discriminate Bad;
inversion Edge;subst;
destruct(lreach_plain2 _ _ _ _ _ _ Tail)as(E & ->);
injection E as Ea Eb El;subst addr buf len;
match type of At with lreach _ _ ?site _ =>
destruct(replay_encoder_origin en u site _ At (conj eq_refl eq_refl))
as(s & key & a & als & art & ptr & t & Parent & Alloc & Returns & -> & Operand)
end;
cbn in Operand;injection Operand as <-;
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Parent))as Reach;
destruct account_alloc_checked as(W & I & Init);
match type of Parent with lreach _ _ ?parent _ =>
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)
as(hp & Heap & _ & Lim & Al)
end;
do 3 eexists;split;[exact Parent|split;[reflexivity|split;[|split;[exact Heap|]]]];
[pose proof Alloc as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Returns);match goal with R:evaluate(_,_)=(Some(panSem.Return _),?z) |- clock (set_var _ _ (set_locals _ ?z))<_=>pose proof(evaluate_clock _ _ _ _ R)end;cbn[set_var set_locals dec_clock set_clock clock]in *;lia|];
intros cache roots upper h out sec Handle Early Order(top & row & peer & root & live & kinds & A & D & Z & Sz & AD & R & Q & G & Paths & Floor & Nodes & Apart);
pose proof(proj1 G)as Hptr;unfold heap_ptr_at in Hptr,Heap;rewrite Hptr in Heap;injection Heap as <-;
match goal with Enter:Qz7e.entry_call _ _ ?xs ?body ?ls ?rt, Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _ =>
destruct(allocated_account_tables_and_value s t last cache roots upper h top out root sec row peer live kinds _ a als art ptr xs body ls rt rv
(path_code _ _ (proj1 M) _ _ Reach) Lim Al A D Z Sz AD R Q Floor Nodes G Paths Apart ltac:(unfold key_workspace_end in Early;lia) ltac:(unfold key_workspace_end in Early;lia) Alloc Returns eq_refl Enter Run)
as(Ptr & Ready & bytes & Width & Ret & Value);
exists bytes,row,peer,root,live,kinds;split;[exact Width|];split;[|split;[|split;[|split;[|exact Value]]]];
[unfold has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ptr
|unfold has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ret
|unfold has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Handle
|destruct Ready as(A2 & D2 & Z2 & Sz2 & AD2 & R2 & Q2 & Graph & Zone & Low & Ns & Away);
unfold account_graph_contents;split;[exact A2|];split;[exact D2|];split;[exact Z2|];split;[exact Sz2|];split;[exact AD2|];
split;[eapply(truncate_row_frame last);[reflexivity|exact R2]|];
split;[eapply(truncate_row_frame last);[reflexivity|exact Q2]|];
exact(conj Graph(conj Zone(conj Low(conj Ns Away))))] end.
Qed.
End Qz1363.

Module Qz1364.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1339 Qz1343 Qz1338 Qz1337 Qz657 Qz133a Qz1330 Qz1332 Qz132f Qz132a Qz1326 Qz1327 Qz12d4 Qz12f0 Qz124c Qz124b Qz1249 Qz39b Qz89c Qz90e Qz909 Qz1269 Qzb55 Qz46 Qz9f7 Qz63 Qzb33 Qz895 Qz128a Qz1270 Qz89f Qz124a Qz128f Qz128d.
Import Qz886 Qz436.
Import Qz1344 Qz1345 Qz1347 Qz869.
Import Qz1348 Qz134b Qz134a.
Import Qz134c Qz128e Qz1250 Qz134e.
Import Qz1361 Qz1316.
Import Qz1362 Qz1363 Qz1293 Qz1292 Qz126f Qz1346 Qz126d Qz1352 Qz1281.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem account_setter_preserves_replay_data {F}(start en caller last:state 64 F)cache roots upper hi bound protect p args pc ls rt ret:
(p=account_delete_site \/exists addr buf len,p=Qz126f.account_insert_site addr buf len) ->calls_here p(strlit "mpt_set")args ->
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->lreach replay en p caller ->
w2n cache<=w2n roots ->
(forall q st,lreach replay en q st ->account_mutation q=true ->clock caller<=clock st ->
exists h out,has_word st(strlit "state_mpt")h /\key_workspace_end out<=hi /\key_workspace_end out<=w2n cache /\account_replay_graph st cache roots upper h out(n2w 1)) ->
Qz7e.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
bounded_replay_tables cache roots protect bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots protect bound last /\replay_registry_interval en upper hi last.
Proof.
intros Choices Here M B Sites Outer At Order Mut Enter Run Tables (Alloc & Old).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
pose proof(path_code _ _ (proj1 M) _ _ Site)as C.
assert(Use:forall h hp out root live kinds vp vn row peer,
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
has_word caller(strlit "state_mpt")h ->((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=hi ->key_workspace_end out<=w2n cache ->
account_graph_contents caller cache roots upper h out(n2w 1)hp row peer root live kinds ->
reached Qz1d.entry_call start(Call(Some(None,None))(strlit "mpt_set")args)caller ->
bounded_replay_tables cache roots protect bound last /\replay_registry_interval en upper hi last).
{ intros h hp out root live kinds vp vn row peer A0 A2 A3 A4 H Cases Low Floor Contents Actual.
destruct(account_setter_call_preserves_resident start caller last args pc ls rt ret (Some(None,None)) h hp out root(n2w 1)live kinds vp vn cache roots upper row peer bound protect M B Sites Actual A0 A2 A3 A4 H Cases Floor ltac:(lia)Contents Tables Enter Run)as(Table & Words).
split;[exact Table|split;[exact(returning_trie_setter_frontier caller last args pc ls rt ret _ C Alloc Enter Run)|intros w L U;rewrite(Words w ltac:(lia)U);exact(Old w L U)]]. }
destruct Choices as[->|(addr & buf & len & ->)];destruct Here as(_ & <-).
- destruct(Mut _ caller At eq_refl (N.le_refl _))as(h & out & H & Low & Floor & hp & row & peer & root & live & kinds & Contents).
exact(Use h hp out root live kinds (n2w 0)(n2w 0)row peer eq_refl eq_refl (ex_intro _ (Const(n2w 0))(conj eq_refl eq_refl)) (ex_intro _ (Const(n2w 0))(conj eq_refl eq_refl)) H (or_introl(conj eq_refl eq_refl))Low Floor Contents Site).
- destruct(reached_account_insert_contents start en caller addr buf len M B Outer At)as(s & tail & hp & Parent & Mark & Time & Heap & Encode).
assert(Op:account_mutation (DecCall buf One(strlit "alloc")[Const(n2w 128)]tail)=true)by(unfold account_mutation;rewrite Mark;reflexivity).
destruct(Mut _ s Parent Op ltac:(lia))as(h & out & H & Low & Floor & Graph).
destruct(Encode cache roots upper h out(n2w 1)H Floor Order Graph)as(bytes & row & peer & root & live & kinds & Width & Ptr & Len & Handle & Contents & Value).
destruct(positive_setter_extent _ _ _ _ _ bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz & Lnz & Ext).
exact(Use h (heap_next hp(n2w 128))out root live kinds hp(n2w bytes)row peer eq_refl eq_refl (ex_intro _ (Var Local buf)(conj eq_refl Ptr))(ex_intro _ (Var Local len)(conj eq_refl Len)) Handle(or_intror(conj Pnz(conj Lnz Value)))Low Floor Contents Site).
Qed.
End Qz1364.

Module Qz1365.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1290 Qz129b Qz1298 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz60 Qz93e Qz50 Qz123a Qz3e Qz3a3 Qz1233 Qz387 Qz1247 Qz100e Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qz1298.scalar_site.
Import Qz129c.
Theorem storage_pass_return {F}(en s t:state 64 F)(P:state 64 F->Prop):
mapped en ->lreach replay en storage_pass_loop s ->(forall a b,state_frame b=state_frame a ->P a ->P b) ->
normal_region_phrase storage_pass_loop s P scalar ->
normal_region_phrase storage_pass_loop s P storage_delete_site ->P s ->evaluate(storage_pass_loop,s)=(None,t) ->P t.
Proof.
intros M Visit Same Insert Delete Initial Run.
refine(normal_region_sound storage_pass_loop s P ProofBatch0064.Qz129c.storage_leaf replay_readers Same _ _ _ (proj1 ProofBatch0064.Qz129c.pass_checked) s t(lr0 _ _)Initial Run).
- intros p Leaf st u At Own Step;destruct(ProofBatch0064.Qz129c.mutation_mark p)eqn:Mark.
2:{ destruct p;cbn[ProofBatch0064.Qz129c.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Step)as(x & _ & ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In p(List.filter ProofBatch0064.Qz129c.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ At Own Step)|exact(Delete _ _ At Own Step)].
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (proj1 M)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qz123a.replay_readers_sound f Reader vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own].
Qed.
End Qz1365.

Module Qz1366.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz129c Qz1298 Qz129d Qz7e Qz100d Qz126e Qz1247 Qz100e Qz5 Qz3 Qz1.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import Qz129e.
Definition digest_pass_tail:=ProofBatch0064.Qz129e.after_pass.
Local Definition at_pass_pair (p:prog 64):=match p with Seq loop _ =>ProofBatch0064.Qz129c.pass_mark loop|_=>false end.
Local Definition at_digest_allocation(p:prog 64):=match p with
|DecCall k _ f [Const n] _=>bool_decide(k=strlit "root") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 32)
|_=>false end.
Local Example previous_pass:
inside_mark at_pass_pair at_digest_allocation replay=true /\List.filter at_pass_pair(subs replay)=[Seq storage_pass_loop digest_pass_tail] /\
List.filter at_digest_allocation(subs storage_pass_loop)=[] /\at_digest_allocation digest_pass_tail=true /\
match digest_pass_tail with DecCall _ _ _ _ tl=>List.filter at_digest_allocation(subs tl)=[]|_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem storage_digest_after_pass {F}(en before:state 64 F):
lreach replay en digest_pass_tail before ->exists s,lreach replay en storage_pass_loop s /\evaluate(storage_pass_loop,s)=(None,before).
Proof.
intros Site;destruct previous_pass as(Check & Pairs & NoLoop & Mark & NoTail).
destruct(lexical_enclosing_site at_pass_pair at_digest_allocation replay en before digest_pass_tail Check Site Mark)as(q & s & Pick & At & Path).
assert(In:List.In q(List.filter at_pass_pair(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Pick]).
rewrite Pairs in In;destruct In as[<-|[]].
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad & _)|[Inside|(z & Run & Tail)]];[discriminate Bad| |].
{ assert(In:List.In digest_pass_tail(List.filter at_digest_allocation(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|exact Mark]).
now rewrite NoLoop in In. }
exists s;split;[exact(lrs _ _ _ _ _ _ At(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(p & t & Edge & Route)];[exact Run|].
inversion Edge;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In digest_pass_tail(List.filter at_digest_allocation(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mark])end.
rewrite NoTail in In;contradiction.
Qed.
End Qz1366.

Module Qz1367.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz129c Qz1298 Qz129d Qz7e Qz100d Qz126e Qz1247 Qz100e Qz5 Qz3 Qz1.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import Qz129e.
Import Qz1366.
Local Abbreviation at_digest_allocation:=Qz1366.at_digest_allocation.
Local Lemma open_binding {F} root(en s caller:state 64 F)target key sh f args tail:
at_digest_allocation target=true ->lreach root en(DecCall key sh f args tail)s ->
lreach(DecCall key sh f args tail)s target caller ->at_digest_allocation(DecCall key sh f args tail)=false ->
exists body ls rt v z,Qz7e.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u /\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Theorem storage_digest_construction {F}(en before:state 64 F):
lreach replay en Qz1366.digest_pass_tail before ->
exists st pc ls rt v z,lreach replay en storage_handle_binding st /\Qz7e.entry_call st(strlit "mpt_from_witness")storage_constructor_args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),z) /\
let u:=set_var(strlit "mpt")v(set_locals(locals st)z)in
exists a als art val t,lreach replay en storage_buf_binding u /\Qz7e.entry_call u(strlit "alloc")[Const(n2w 96)]a als art /\
evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\
let first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in
lreach replay en storage_pass_loop first /\evaluate(storage_pass_loop,first)=(None,before).
Proof.
intros Site.
assert(C:inside_mark ProofBatch0064.Qz129e.make_storage at_digest_allocation replay=true)by(vm_compute;reflexivity).
destruct(lexical_enclosing_site ProofBatch0064.Qz129e.make_storage at_digest_allocation replay en before digest_pass_tail C Site(proj1(proj2(proj2(proj2 Qz1366.previous_pass)))))as(q & st & Is & Make & Path).
assert(In:List.In q(List.filter ProofBatch0064.Qz129e.make_storage(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj1(proj2 ProofBatch0064.Qz129e.actual_storage_region))in In;destruct In as[<-|[]].
destruct(open_binding _ _ _ _ digest_pass_tail _ _ _ _ _ eq_refl Make Path eq_refl)as(pc & ls & rt & v & z & Enter & Run & BufAt & Tail).
exists st,pc,ls,rt,v,z;split;[exact Make|split;[exact Enter|split;[exact Run|]]].
destruct(open_binding _ _ _ _ digest_pass_tail _ _ _ _ _ eq_refl BufAt Tail eq_refl)as(a & als & art & val & t & Alloc & Returns & Pass & Next).
exists a,als,art,val,t;split;[exact BufAt|split;[exact Alloc|split;[exact Returns|]]].
destruct(lreach_first _ _ _ _ Next)as[(D & _)|(q & s & Edge & Rest)];[discriminate D|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _ (Const _) = Some _ |- _=>cbn[eval]in Eq;injection Eq as <- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(D & _)|[Inside|(last & Done & Last)]];[discriminate D| |].
{ assert(In:List.In digest_pass_tail(List.filter at_digest_allocation(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|reflexivity]).
rewrite(proj1(proj2(proj2 Qz1366.previous_pass)))in In;contradiction. }
split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(p & u & E & Route)];[exact Done|].
inversion E;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In digest_pass_tail(List.filter at_digest_allocation(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity])end.
rewrite(proj2(proj2(proj2(proj2 Qz1366.previous_pass))))in In;contradiction.
Qed.
End Qz1367.

Module Qz1368.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem storage_pass_keeps_floor {F}(start en s t:state 64 F)h out buf low:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
key_workspace_end out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out(n2w 1)buf low ->evaluate(storage_pass_loop,s)=(None,t) ->storage_graph_above t h out(n2w 1)buf low.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
apply(storage_pass_return en s t (fun st=>storage_graph_above st h out(n2w 1)buf low)(path_mapped _ _ _ _ M Outer) Visit);[| | |exact Own|exact Run].
- intros a b E;change(storage_graph_above(state_frame a)h out(n2w 1)buf low ->storage_graph_above(state_frame b)h out(n2w 1)buf low);now rewrite E.
- intros st z At Graph Ev.
apply(normal_storage_insertion_above start en st z h out(n2w 1)buf low Bound Base M B Outer(ProofBatch0064.Qz129c.lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Graph|exact Ev].
+ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H.
+ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))At);exact Buf.
- intros caller z At(hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz1d.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H. }
destruct(returning_zero_setter_call_floor start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia) M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow).
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qz1368.

Module Qz1369.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import Qz1252 Qz124e Qz126c Qz1251 Qz124d Qz124a Qz7e Qz1250 Qz100a Qz17e Qz14f Qz4b.
Import Ast.
Import Qz3 Qz5 Qz1 Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1269 Qz126a Qz1294.
Theorem allocated_storage_older_words {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->1<=n<=33 ->
has_word s(strlit "w")(n2w n) ->witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
Qz7e.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "enc")val(set_locals(locals s)t) in
List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->
Qz7e.entry_call bound(strlit "memcpy")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
forall w,w2n w+8<=w2n hp ->memory last w=memory s w.
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0063.Qz126c.alloc_decl eq_refl eq_refl)
as(size & -> & Eq & Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as <-.
set(en:=set_locals als(dec_clock s))in *.
destruct(returning_replay_buffer en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return & Fit & New & _).
assert(Cb:code bound=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(checked_scalar_call_argument bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy memcpy_table eq_refl Arg0)as(dst & B & Dest & Darg).
destruct(checked_scalar_call_argument bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy memcpy_table eq_refl Arg2)as(len & _ & Input & Larg).
assert(L:has_word bound(strlit "w")(n2w n))by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as <-.
change(FLOOKUP(locals s |+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as <-.
subst body;set(z:=set_locals ls(dec_clock bound))in *.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n heap_limit)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(copied_range z last hp n ret Darg Larg Small Range Copied)as Words.
destruct(heap_alloc_return en t _ val C Narg Run)as(base & _ & _ & _ & _ & Mem & _).
intros w Old;rewrite(Words w) by (left;exact Old). exact(f_equal(fun m=>m w)Mem).
Qed.
End Qz1369.

Module Qz136a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Import Ast.
Import Qz5 Qz3 Qz1 Qz19d.
Import lemmas.
Import extra.

Import panLang.
Import panProps.
Import Qz1251 Qz1250 Qz101c Qz100d Qz31f Qz7e Qzdb Qz124c Qz124d.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:
allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\
allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1269 Qz1296.
Import Qz3b0 Qz3af.
Theorem storage_encoding_older_words {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret
h hp out root sec live kinds (buf:word 64) region:
code en=guest_table ->lreach replay en q s ->calls_here q(strlit "u256_to_be_min")xs ->
has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
Qz7e.entry_call s(strlit "u256_to_be_min")xs a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var(strlit "n")val(set_locals(locals s)t) in
lreach replay en tail bound ->calls_here tail(strlit "rlp_encode_bytes")ys ->
Qz7e.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->
evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->
forall w,w2n w+8<=w2n buf ->memory last w=memory s w.
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(lreach_code _ _ _ _ C At)as Code;pose proof(lreach_code _ _ _ _ C Next)as Cb.
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(allcalls_reach _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)
as(dst & -> & E & D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
pose proof(frame_slot_offset buf 8 ltac:(lia))as Off8.
destruct(scalar_bytes_output (set_locals als(dec_clock s)) t _ val Code D ltac:(lia) Run)as(len & V & Size & G & ScalarWords).
assert(BufB:has_word bound(strlit "vbuf")buf)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:has_word bound(strlit "n")len)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(dst & B & Dest & Darg).
destruct(checked_scalar_call_argument bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)
as(n & _ & Input & Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as <-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as <-.
subst b;pose proof(frame_slot_offset buf 40 ltac:(lia))as Off40.
destruct(short_bytes_output (set_locals bls(dec_clock bound)) last _ len ret Cb Darg Narg ltac:(lia) ltac:(lia) Enc)as(k & Width & Ret & Gb & Bytes).
intros w Old;rewrite(Bytes w) by (left;lia). apply ScalarWords;left;lia.
Qed.
End Qz136a.

Module Qz136b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1295 Qz1297 Qz1251 Qz126e Qz126d Qz1247 Qz100d Qz100e Qz7e Qzfb8 Qz1 Qz17 Qz1d Qz5 Qz3 Qz19d Qz1a3 Qz124b Qz4b Qz124a Qz124d Qz162 Qz31f Qz5e3 Qz43b Qz43c Qz434 Qz2f4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with
|Call _ f [Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc")
|_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true /\
List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma matched_binding {F} root(en s caller:state 64 F) key sh f args tail:
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->
exists a ls rt val t,Qz7e.entry_call s f args a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound /\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(q & u & Edge & Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Local Example alloc40_checked:
forallb(excluded_entry (fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true /\
forallb(excluded_entry (fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1269 Qz89f.
Import Qz1369 Qz136a Qz1298.
Theorem storage_insert_prefix_older_words {F}(start en s caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->
forall h hp out root sec live kinds (buf:word 64) region,
has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
forall w,w2n w+8<=w2n buf ->w2n w+8<=w2n hp ->memory caller w=memory s w.
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a & als & art & val & t & Scalar & Run & Bound & Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b & bls & brt & rv & z & Rlp & Enc & BufAt & Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c & cls & crt & ptr & u & Alloc & Returns & Pair & ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad & _)|[Wrong|(v & Copied & Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb & cs & ct & cv & last & Copy & CopyRun & ->).
destruct(lreach_plain2 _ _ _ _ _ _ Final)as(_ & ->).
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
pose proof(storage_encoding_older_words en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At (conj eq_refl eq_refl) Buf Cap Graph Zone Away Scalar Run Bound (conj eq_refl eq_refl) Rlp Enc)as Older.
destruct(returned_storage_encoding_region en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At (conj eq_refl eq_refl) Buf Cap Graph Zone Away Scalar Run Bound (conj eq_refl eq_refl) Rlp Enc)as(n & Size & R & New & More & Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)
as(real & Ptr & _ & Limit & Align).
pose proof(proj1 New)as Heap;change(heap_ptr_at st hp)in Heap;unfold heap_ptr_at in Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Len:has_word st(strlit "w")(n2w n))by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
pose proof(allocated_storage_older_words st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region
(path_code _ _ (proj1 Map) _ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as CopyFrame.
intros w Bbuf Bhp;change(memory last w=memory s w);rewrite(CopyFrame w Bhp);exact(Older w Bbuf).
Qed.
End Qz136b.

Module Qz136c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz128d Qz124b Qz1269 Qz128a Qz1250 Qz124a Qz7e Qz19d Qz1d Qz17 Qz31f Qz886 Qz4be Qz1 Qz5 Qz3 Qz89f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example setter_decl:FLOOKUP guest_table(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Import Qz1343 Qz909 Qz162.
Theorem returning_positive_setter_call_words {F}(start caller last:state 64 F) kind m address bytes buf len body ls rt ret
h hp out root sec live kinds vp vn end_:
let args:=[Var Local m;address;panLang.Const bytes;Var Local buf;Var Local len] in
(bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(Call kind(strlit "mpt_set")args)caller ->
Qz7e.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->has_word caller buf vp ->has_word caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval (key_workspace_end out) (w2n h)end_)live kinds ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory last w=memory caller w.
Proof.
intros args Width M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter setter_decl eq_refl eq_refl)as(k & _ & Key & Klen).
injection Key as <-.
refine(positive_replay_setter_words start (set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret bytes Width
M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Klen Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
End Qz136c.

Module Qz136d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1298 Qz128e Qz1299 Qz124b Qz124c Qz124a Qz1269 Qz1037 Qz89f Qz124d Qz1251 Qz4b Qz1 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Import Qz128f Qz126e Qz1247.
Import Qz136b Qz136c Qz909.
Theorem returned_storage_preserves_older {F}(start en s caller last:state 64 F) body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en ProofBatch0064.Qz1298.scalar_site s ->lreach ProofBatch0064.Qz1298.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->
Qz7e.entry_call caller(strlit "mpt_set")
[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
forall h hp out root sec live kinds (buf:word 64)low,let end_:=w2n buf+96 in
let region:=OutsideInterval low (w2n h)end_ in
key_workspace_end out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->end_<dimword 64 ->
w2n h+16<=w2n buf ->end_<=w2n hp ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
forall w,key_workspace_end out<=w2n w ->w2n w+8<=low ->low<=w2n h ->memory last w=memory s w.
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(storage_insert_from_scalar start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Handle & New & Zone & Payload).
set(top:=heap_next hp(n2w 40))in *.
destruct(positive_setter_extent top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)
as(Pnz & Lnz & Ext).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
assert(Weaker:witness_paths caller(w2n top)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor & Outside);split;[lia|exact Outside]. }
destruct(returning_positive_setter_call_words start caller last (Some(None,None))(strlit "mpt")
(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")body ls rt ret
h top out root sec live kinds hp (n2w bytes)end_ (or_intror eq_refl) M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New
ltac:(unfold end_;lia)ltac:(lia)Weaker)as(next & Heap & Al & Grow & Words).
intros w Base Old Hlow;rewrite(Words w Base ltac:(lia)).
- apply(storage_insert_prefix_older_words start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away);lia.
- intros ->;lia.
- intros(n & In & Offset);specialize(Nodes n In);lia.
Qed.
End Qz136d.

Module Qz136e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz129a Qz1298 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz124b Qz124c Qz1269 Qz89f Qz124d Qz1251 Qz1 Qz3c Qz1b Qzfb8 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qz1298.scalar_site.
Import Qz1290.
Import Qz136d Qz129b.
Theorem normal_storage_insertion_words {F}(start en s t:state 64 F)h out sec buf low:
key_workspace_end out<=low ->low<=w2n h ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en scalar s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out sec buf low ->evaluate(scalar,s)=(None,t) ->forall w,key_workspace_end out<=w2n w ->w2n w+8<=low ->memory t w=memory s w.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away)Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & a & E1 & R1 & ->).
destruct(normal_lexical_binding _ _ _ _ _ _ _ R1)as(v & b & E2 & R2 & ->).
destruct(normal_lexical_binding _ _ _ _ _ _ _ R2)as(w & c & E3 & R3 & ->).
destruct(seq_done _ _ _ _ R3)as(caller & Copy & Setter).
destruct(call_none _ _ _ _ Setter)as(body & ls & rt & ret & last & Enter & Exec & ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
intros addr Lo Hi;exact(returned_storage_preserves_older start en s caller last body ls rt ret M B Outer At Route Site Enter Exec
h hp out root sec live kinds buf low Bound ltac:(lia) Nodes H Buf Cap Room Fit Graph Paths Away addr Lo Hi Start).
Qed.
End Qz136e.

Module Qz136f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz136e Qz909.
Theorem storage_pass_keeps_words {F}(start en s t:state 64 F)h out buf low (word_at:word 64):
key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
key_workspace_end out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out(n2w 1)buf low ->evaluate(storage_pass_loop,s)=(None,t) ->memory t word_at=memory s word_at.
Proof.
intros Lo Hi M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
assert(Initial:storage_graph_above s h out(n2w 1)buf low /\memory s word_at=memory s word_at)by auto.
refine(proj2 (storage_pass_return en s t (fun st=>storage_graph_above st h out(n2w 1)buf low /\memory st word_at=memory s word_at)(path_mapped _ _ _ _ M Outer) Visit _ _ _ Initial Run)).
- intros a b E;change((storage_graph_above(state_frame a)h out(n2w 1)buf low /\memory(state_frame a)word_at=memory s word_at) -> (storage_graph_above(state_frame b)h out(n2w 1)buf low /\memory(state_frame b)word_at=memory s word_at));now rewrite E.
- intros st z At (Graph & Same) Ev.
pose proof(ProofBatch0064.Qz129c.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:has_word st(strlit "mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H).
assert(Buffer:has_word st(strlit "vbuf")buf)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))At);exact Buf).
split;[exact(normal_storage_insertion_above start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
rewrite(normal_storage_insertion_words start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev word_at Lo Hi);exact Same.
- intros caller z At((hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) & Same) Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz1d.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H. }
destruct(returning_zero_setter_call_words start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia) M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow & Words).
split;[|change(memory last word_at=memory s word_at);rewrite(Words word_at Lo ltac:(lia));[exact Same|intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia]].
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qz136f.

Module Qz1370.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1290 Qz129b Qz1298 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz60 Qz93e Qz50 Qz123a Qz3e Qz3a3 Qz1233 Qz387 Qz1247 Qz100e Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qz1298.scalar_site.
Import Qz129c.
Theorem storage_pass_mutation_at {F}(en s t:state 64 F) p(P:state 64 F->Prop):
mapped en ->lreach replay en storage_pass_loop s ->(forall a b,state_frame b=state_frame a ->P a ->P b) ->
normal_region_phrase storage_pass_loop s P scalar ->
normal_region_phrase storage_pass_loop s P storage_delete_site ->P s ->lreach storage_pass_loop s p t ->ProofBatch0064.Qz129c.mutation_mark p=true ->P t.
Proof.
intros M Visit Same Insert Delete Initial At Mut.
assert(Atom:forall q,ProofBatch0064.Qz129c.storage_leaf q=true ->normal_region_phrase storage_pass_loop s P q).
{ intros q Leaf st u Reach Own Step;destruct(ProofBatch0064.Qz129c.mutation_mark q)eqn:Mark.
2:{ destruct q;cbn[ProofBatch0064.Qz129c.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Step)as(x & _ & ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In q(List.filter ProofBatch0064.Qz129c.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ Reach Own Step)|exact(Delete _ _ Reach Own Step)]. }
assert(Bind:forall key sh f args tail (st u:state 64 F),replay_readers f=true ->lreach storage_pass_loop s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Reader Reach Edge Own;inversion Edge;subst.
match goal with Enter:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (proj1 M)Visit)Reach)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qz123a.replay_readers_sound f Reader vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own]. }

destruct(normal_region_at_site storage_pass_loop s P ProofBatch0064.Qz129c.storage_leaf replay_readers Same Atom Bind p t (proj1 ProofBatch0064.Qz129c.pass_checked)Initial At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
destruct(ProofBatch0064.Qz129c.mutation_mark q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qz129c.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter ProofBatch0064.Qz129c.mutation_mark(subs ProofBatch0064.Qz1298.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite ProofBatch0064.Qz129c.scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[ProofBatch0064.Qz129c.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End Qz1370.

Module Qz1371.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz136e Qz909.
Import Qz1370.
Theorem storage_mutation_graph_and_words {F}(start en s t:state 64 F)h out buf low p:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
key_workspace_end out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out(n2w 1)buf low ->lreach storage_pass_loop s p t ->ProofBatch0064.Qz129c.mutation_mark p=true ->storage_graph_above t h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory t word_at=memory s word_at.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Path Mark.
assert(Initial:storage_graph_above s h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory s word_at=memory s word_at)by auto.
refine(storage_pass_mutation_at en s t p (fun st=>storage_graph_above st h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory st word_at=memory s word_at)(path_mapped _ _ _ _ M Outer) Visit _ _ _ Initial Path Mark).
- intros a b E;change((storage_graph_above(state_frame a)h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory(state_frame a)word_at=memory s word_at) -> (storage_graph_above(state_frame b)h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory(state_frame b)word_at=memory s word_at));now rewrite E.
- intros st z At (Graph & Same) Ev.
pose proof(ProofBatch0064.Qz129c.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:has_word st(strlit "mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H).
assert(Buffer:has_word st(strlit "vbuf")buf)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))At);exact Buf).
split;[exact(normal_storage_insertion_above start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
intros word_at Lo Hi;rewrite(normal_storage_insertion_words start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev word_at Lo Hi);exact(Same word_at Lo Hi).
- intros caller z At((hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) & Same) Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz1d.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H. }
destruct(returning_zero_setter_call_words start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia) M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow & Words).
split;[|intros word_at Lo Hi;change(memory last word_at=memory s word_at);rewrite(Words word_at Lo ltac:(lia));[exact(Same word_at Lo Hi)|intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia]].
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qz1371.

Module Qz1372.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import Qz136f Qz12a0 Qz6ac Qz1a2 Qz5f.
Import Qz1371 Qz31c.
Theorem storage_mutation_from_constructor {F}(start en before:state 64 F)ws entryhp lo hi p:
ProofBatch0064.Qz129c.mutation_mark p=true ->storage_replay_target p=true ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
exists st fence h out buf,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\w2n fence<=w2n h /\
has_word before(strlit "mpt")h /\has_word before(strlit "vbuf")buf /\w2n buf+96<dimword 64 /\w2n h+16<=w2n buf /\key_workspace_end out<=hi /\storage_graph_above before h out(n2w 1)buf(N.max(key_workspace_end out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros Mark Target M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_pass_origin en before p At Target)as(st & pc & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs & _ & _ & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Done))as End.
cbn[clock set_clock set_locals dec_clock set_var]in *;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence & Fp & _).
destruct(reached_replay_constructor_frontier start en st z storage_handle_binding storage_constructor_args pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp (lreach_reached _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)
as(h & out & root & live & kinds & -> & Hash & Graph & Paths & Rise & Nodes & Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(reached_storage_buffer_region start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hg;change(heap_ptr_at u(heap_next h(n2w 16)))in Hg;change(heap_ptr_at u hp)in Ptr;unfold heap_ptr_at in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as <-.
set(buf:=heap_next h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & Work & Live & _ & _ & _ & _ & _ & _ & _ & Above).
set(low:=N.max(key_workspace_end out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:witness_paths u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(protect_decoded_region u buf h low _ live kinds ltac:(lia) Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:has_word u(strlit "mpt")h)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in *.
assert(Hfirst:has_word first(strlit "mpt")h)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:has_word first(strlit "vbuf")buf)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:storage_graph_above first h out(n2w 1)buf low).
{ exists(heap_next buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _ (Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))Done);exact Hfirst.
- assert(Vb:has_word before(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz129c.pass_checked)))Done);exact Vfirst. }
destruct(storage_mutation_graph_and_words start en first before h out buf low p M B Sites Outer Visit Hfirst Vfirst (N.le_max_l _ _) Low Cap Bound Own Done Mark)as(Gr & Wpass).
split;[exact Vb|split;[exact Cap|split;[exact Bound|split;[destruct Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash);unfold key_workspace_end;lia|split;[exact Gr|]]]]].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash).
assert(WorkLo:key_workspace_end out<=w2n addr)by(unfold key_workspace_end;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
rewrite(Wpass addr WorkLo ltac:(unfold low;lia)).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qz12a4.reached_witness_constructor_arenas start st storage_handle_binding storage_constructor_args 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old & fp & sp & Arena & Ord).
unfold heap_ptr_at in Fp;rewrite(proj1 Arena)in Fp;injection Fp as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qz12a4.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(returning_replay_preserves_older_words(set_locals ls(dec_clock st))z old fp sp (ValWord h) Ms Arena Ord Run) addr AddrFloor Old)as Keep.
destruct Alloc as(vs2 & _ & Lookup2 & _).
pose proof(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(allocating_call_memory vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qz1372.

Module Qz1373.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import Qz136f Qz12a0 Qz6ac Qz1a2 Qz5f.
Import Qz1371 Qz31c.
Import Qz1372 Qz909.
Theorem storage_deletion_concrete_frame {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en storage_delete_site before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
Qz7e.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Const(n2w 0);Const(n2w 0)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
exists st fence hp next,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\heap_ptr_at before hp /\heap_ptr_at last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(storage_mutation_from_constructor start en before ws entryhp lo hi storage_delete_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior)
as(st & fence & h & out & buf & Make & Earlier & HpSt & Rise & Handle & Buf & Cap & Room & Work & (hp & root & live & kinds & End & Graph & Nodes & Paths & Away) & Old).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
destruct(returning_zero_setter_call_words start before last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(Const(n2w 32))pc ls rt ret h hp out root(n2w 1)live kinds (w2n buf+96)
(N.max(key_workspace_end out)(w2n fence)) (N.le_max_l _ _) ltac:(pose proof Graph as(_ & _ & _ & G & _);lia) M B Sites Site Enter Run Handle Graph ltac:(lia) End Paths)
as(next & r & more & ks & Updated & Safe & Growth & Words).
exists st,fence,hp,next;split;[exact Make|split;[exact Earlier|split;[exact HpSt|split;[exact(proj1 Graph)|split;[exact(proj1 Updated)|split;[lia|split;[exact(proj1 Growth)|]]]]]]].
intros addr Lo Hi;split;[exact(Old addr Lo Hi)|apply Words;try lia].
- intros ->;lia.
- intros(n & In & Offset);specialize(Nodes n In);lia.
Qed.
End Qz1373.

Module Qz1374.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import Qz136f Qz12a0 Qz6ac Qz1a2 Qz5f.
Import Qz1371.
Import Qz1372 Qz909.
Import Qz136b Qz136c Qz128f Qz126e Qz31c.
Theorem storage_insertion_concrete_frame {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en storage_insert_site before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
Qz7e.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
exists st fence hp next,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\heap_ptr_at before hp /\heap_ptr_at last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(lexical_enclosing_site ProofBatch0064.Qz1298.scalar_mark ProofBatch0064.Qz1298.insert_mark replay en before storage_insert_site (proj1 ProofBatch0064.Qz1298.insert_in_scalar)At eq_refl)as(q & s & Mark & Scalar & Route).
assert(Seen:List.In q(List.filter ProofBatch0064.Qz1298.scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scalar)|exact Mark]).
rewrite(proj2 ProofBatch0064.Qz1298.insert_in_scalar)in Seen;destruct Seen as[<-|[]].
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Route))as Time.
destruct(storage_mutation_from_constructor start en s ws entryhp lo hi ProofBatch0064.Qz1298.scalar_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Scalar (fun st Mk E=>Prior st Mk ltac:(lia)))
as(st & fence & h & out & buf & Make & Earlier & HpSt & Rise & Handle & Buf & Cap & Room & Work & (hp & root & live & kinds & End & Graph & Nodes & Paths & Away) & Old).
set(region:=OutsideInterval(N.max(key_workspace_end out)(w2n fence))(w2n h)(w2n buf+96))in *.
destruct(storage_insert_from_scalar start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Hbefore & New & Zone & Payload).
set(top:=heap_next hp(n2w 40))in *.
destruct(positive_setter_extent top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz & Lnz & Ext).
assert(Weaker:witness_paths before(w2n top)(OutsideInterval(key_workspace_end out)(w2n h)(w2n buf+96))live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor2 & Outside);split;[lia|exact Outside]. }
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
destruct(returning_positive_setter_call_words start before last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")pc ls rt ret
h top out root(n2w 1)live kinds hp (n2w bytes)(w2n buf+96)(or_intror eq_refl) M B Site Enter Run Hbefore Ptr Len Pnz Lnz Payload New ltac:(lia)ltac:(lia)Weaker)
as(next & HpNext & Al & Inc & Frame).
exists st,fence,top,next;split;[exact Make|split;[lia|split;[exact HpSt|split;[exact(proj1 New)|split;[exact HpNext|split;[lia|split;[lia|]]]]]]].
intros addr Lo Hi;split.
- rewrite(storage_insert_prefix_older_words start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away addr ltac:(lia) ltac:(lia));exact(Old addr Lo Hi).
- apply Frame;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End Qz1374.

Module Qz1375.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz12f0 Qz1228.
(** Both tables, including the free lists and journal links, fit below a
    fixed buffer. The actual heap pointer can advance during the storage pass. *)
Import Qz1316 Qz1321 Qz46 Qz1346.
Theorem matching_row_storage_frame {F}(prior caller last:state 64 F) old_top fence row old hi:
reusable_instance_ready prior old_top old ->truncate_row caller fence row ->table_address row=table_address old ->hi<=w2n(table_address old) ->
memaddrs last=memaddrs caller ->be last=be caller ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a /\memory last a=memory caller a) ->
truncate_row last fence row.
Proof.
intros O R Addr Low Dom Byte Words.
assert(Head:w2n(table_address old)+88<=w2n old_top).
{ destruct O as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
assert(Ready:reusable_instance_ready caller old_top row).
{ apply(matching_row_before_heap caller prior fence old_top row old (proj1 R) O);[|exact Addr].
intros off Cases;rewrite Addr;assert(E:w2n(table_address old+n2w off)%w=w2n(table_address old)+off)by(apply frame_slot_offset;pose proof(w2n_lt old_top);destruct Cases;lia).
exact(proj1(Words (table_address old+n2w off)%w ltac:(lia) ltac:(destruct Cases;lia))). }
apply(truncate_row_segments caller last fence row R Dom Byte).
intros b n a Seg Cell;destruct(replay_segment_interval caller old_top row b n a Ready Seg Cell)as(L & H).
exact(proj2(Words a ltac:(rewrite Addr in L;lia) H)).
Qed.
Theorem storage_setter_keeps_table_pair {F}(prior caller last:state 64 F) old_top fence cache roots protect args pc ls rt ret hi:
heap_ptr_at prior old_top ->replay_table_pair cache roots protect prior ->
bounded_replay_tables cache roots protect fence caller ->hi<=w2n cache ->hi<=w2n roots ->
code caller=guest_table ->Qz7e.entry_call caller(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a /\memory last a=memory caller a) ->
bounded_replay_tables cache roots protect fence last.
Proof.
intros Hp (top & x & y & H & _ & X & Y & _ & _ & Rx & Ry & _) (Alloc & r & q & A & B & W & Z & R & Q & Apart & P) L U C Enter Run Words.
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[exact(returning_trie_setter_frontier caller last args pc ls rt ret _ C Alloc Enter Run)|].
exists r,q;split;[exact A|split;[exact B|split;[exact W|split;[exact Z|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(matching_row_storage_frame prior caller last old_top fence r x hi (proj1 Rx) R ltac:(congruence) ltac:(now rewrite X) D Byte Words).
- exact(matching_row_storage_frame prior caller last old_top fence q y hi (proj1 Ry) Q ltac:(congruence) ltac:(now rewrite Y) D Byte Words).
Qed.
End Qz1375.

Module Qz1376.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import Qz136f Qz12a0 Qz6ac Qz1a2 Qz5f.
Import Qz1371 Qz31c.
Import Qz1372 Qz909.
Import Qz1373 Qz1374 Qz1375 Qz12d7 Qz1316 Qz1346 Qz40a.
Theorem storage_setter_preserves_replay_data {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret p args cache roots protect bound upper:
(p=storage_delete_site \/p=storage_insert_site) ->calls_here p(strlit "mpt_set")args ->
w2n ws<=w2n upper ->hi<=w2n cache ->hi<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en upper hi st /\replay_table_pair cache roots protect st) ->
Qz7e.entry_call before(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
bounded_replay_tables cache roots protect bound before ->replay_registry_interval en upper hi before ->
bounded_replay_tables cache roots protect bound last /\replay_registry_interval en upper hi last.
Proof.
intros Choices Here WsUpper Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run Tables Reg.
assert(Narrow:forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st).
{ intros st Make Time;destruct(Prior st Make Time)as(((hp & H & R & Cap) & W) & _).
split;[exists hp;split;[exact H|lia]|intros addr L U;exact(W addr L ltac:(lia))]. }
assert(Actual:exists st fence hp next,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\heap_ptr_at before hp /\heap_ptr_at last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr).
{ destruct Choices as[->| ->];destruct Here as(_ & <-).
- exact(storage_deletion_concrete_frame start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run).
- exact(storage_insertion_concrete_frame start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run). }
destruct Actual as(st & fence & hp & next & Make & Earlier & Ptr & _ & _ & _ & _ & Words).
destruct(Prior st Make Earlier)as(((top & Top & FitTop & _) & _) & Pair).
unfold heap_ptr_at in Ptr;rewrite Ptr in Top;injection Top as <-.
pose proof(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer) At)as C.
split;[exact(storage_setter_keeps_table_pair st before last fence bound cache roots protect args pc ls rt ret hi Ptr Pair Tables Cmin Rmin C Enter Run Words)|].
destruct Reg as(Alloc & Old);split;[exact(returning_trie_setter_frontier before last args pc ls rt ret _ C Alloc Enter Run)|].
intros addr L U;rewrite(proj2(Words addr L ltac:(lia)));exact(Old addr L U).
Qed.
End Qz1376.

Module Qz1377.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129e Qz129b Qz12aa Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12b8 Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Theorem checked_storage_deletion_frames {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->storage_deletion_frames start.
Proof.
intros M B Sites en s h out buf Outer Visit H Buf Cap Room caller t At
(hp & root & live & kinds & Fit & Graph & Paths & Away) Run.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz1d.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz129c.pass_checked))At);exact H. }
destruct(returning_zero_setter_call start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow).
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
(key_workspace_end out)Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|exact(conj End(conj Safe Clear))].
Qed.
End Qz1377.

Module Qz1378.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Parameters.
Import Qz123b Qz1232 Qz12c1 Qz12c2 Qz123a Qz1239 Qz1235 Qz12bf Qz12d5 Qz12d6 Qz1290 Qze1d Qz1227 Qz67b Qz9fd Qzd6c Qz1250 Qz2ff Qz1a3 Qz1d Qz31f Qz7e Qz100d Qz1247 Qz2f4.
Open Scope N_scope.
Import Qz12d7 Qz12d9 Qz12d8 Qz12da Qz5e3 Qz40a Qzdea Qze55.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1307 Qz1309 Qz130d Qz130c Qz130b Qz100e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz130e.
Import Qz1360 Qz1364 Qz1376 Qzea6 Qz129e Qz1367 Qz1293 Qz1292 Qz126f Qz129b Qz1377 Qz126d Qz1316 Qz5f2 Qz60f Qz436 Qz891 Qz2f0 Qz97e Qz869 Qz89f.
Import Qz129c Qz1298.
Local Definition setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition account_writes(p:prog 64):Prop:=p=account_delete_site \/exists addr buf len,p=Qz126f.account_insert_site addr buf len.
Local Lemma replay_setter_sites {F}(en caller:state 64 F)p args:
lreach replay en p caller ->calls_here p(strlit "mpt_set")args ->
(p=storage_delete_site \/p=storage_insert_site) \/account_writes p.
Proof.
intros Path Here;assert(Mark:setter_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter setter_site(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]).
let ps:=eval vm_compute in (List.filter setter_site(subs replay))in change(List.In p ps)in In.
repeat destruct In as[<-|In];try contradiction;first[ left;left;reflexivity|left;right;reflexivity|right;left;reflexivity|right;right;do 3 eexists;reflexivity].
Qed.
Theorem replay_setter_from_prior_calls {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1d.entry_call start 0 ->saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
lreach after_root_table gate p caller ->calls_here p(strlit "mpt_set")args ->Qz7e.entry_call caller(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach after_root_table gate q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound last /\replay_registry_interval en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ First (ProofBatch0064.Qz12da.lexical_compose _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>after_cache_copy ->lreach replay en q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(replay_suffix_at en copied gate st q Copy New D1 D2 Path)T). }
destruct(replay_setter_sites en caller p args All Here)as[Storage|Account].
- eapply(storage_setter_preserves_replay_data start en caller last ws cache lo hi pc ls rt ret p args cache roots _ bound upper);try eassumption;try lia.
intros st Make T;destruct(Prior storage_handle_binding st ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & I);exact(conj I Pair).
- apply(account_setter_preserves_replay_data start en caller last cache roots upper hi bound (old_cache_words cache)p args pc ls rt ret Account Here M B Sites En All Order);[|exact Enter|exact Run|exact Tables|exact Reg].
intros q st Path Mut T.
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=hi)by(intros out H;specialize(Hash out H);unfold key_workspace_end;lia).
assert(Items:forall x,lreach replay en account_cache_item x ->clock st<clock x ->exists r,has_word x(strlit "sw")(table_address r) /\reusable_instance_ready x cache r /\table_bytes r=20).
{ intros x Item When;destruct(Prior account_cache_item x ltac:(discriminate) ltac:(discriminate) Item ltac:(lia))as(_ & Words).
destruct(replay_item_from_interval en x cache upper bs row storage hi _ (path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor (or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en account_constructor x ->clock st<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior account_constructor x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
destruct(account_mutation_from_prior_history start en st cache roots upper ws lo hi(old_cache_words cache)q M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>replay_cache_local copied s cache account_tail Cache(fixed_binding_tail _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate) Path))
(fun out H=>N.le_trans _ hi (w2n cache) (Below out H)ltac:(lia))Order (fun ptr H=>N.le_trans _ hi (w2n cache) (Nib ptr H) ltac:(lia)) Items Constructor Path Mut)as(h & out & Handle & HashOut & Graph).
exists h,out;split;[exact Handle|split;[exact(Below out HashOut)|split;[pose proof(Below out HashOut);lia|exact Graph]]].
Qed.
End Qz1378.

Module Qz1379.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129e Qz129c Qz129b Qz12aa Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1377 Qz869 Qz123a.
Local Example no_pass_in_mutations:
List.filter ProofBatch0064.Qz129c.pass_mark(subs ProofBatch0064.Qz1298.scalar_site)=[] /\
List.filter ProofBatch0064.Qz129c.pass_mark(subs storage_delete_site)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem storage_pass_finishes_with_graph {F}(start en s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->replay_path_registry start ->
reached Qz1d.entry_call start replay en ->lreach replay en storage_pass_loop s ->
evaluate(storage_pass_loop,s)=(None,t) ->
exists h out buf,has_word t(strlit "mpt")h /\storage_loop_graph t h out(n2w 1)buf.
Proof.
intros M B P S Sites Registry Outer At Run.
destruct(Registry en Outer)as(ws & hp & lo & hi & Floor & Space & Heap & Lim & Fit & Hi & Ws & Layout & Frames).
destruct(initialized_storage_pass start en s ws hp lo hi storage_pass_loop M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At eq_refl)
as(first & h & out & buf & Visit & Tail & H & Buf & Cap & Room & Init).
pose proof(checked_storage_deletion_frames start M B Sites en first h out buf Outer Visit H Buf Cap Room)as Delete.
destruct(storage_pass_preservers start en first h out (n2w 1) buf M B Outer Visit H Buf Cap Room Delete)as(Atomic & Bind).
pose proof(ProofBatch0064.Qz129c.pass_checked)as(Check & MH & VH & Leaves).
pose proof(normal_region_at_site storage_pass_loop first (fun st=>storage_loop_graph st h out(n2w 1)buf)
ProofBatch0064.Qz129c.storage_leaf replay_readers (fun a b=>ProofBatch0064.Qz129c.storage_frame a b h out(n2w 1)buf) Atomic Bind _ _ Check Init Tail)as Status.
assert(Own:storage_loop_graph s h out(n2w 1)buf).
{ destruct Status as[(_ & Done)|(q & u & Leaf & Reach & _ & Route)];[exact Done|].
assert(Inside:List.In storage_pass_loop(List.filter ProofBatch0064.Qz129c.pass_mark(subs q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity]).
destruct(ProofBatch0064.Qz129c.mutation_mark q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qz129c.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[rewrite(proj1 no_pass_in_mutations)in Inside|rewrite(proj2 no_pass_in_mutations)in Inside];contradiction.
- destruct q;cbn[ProofBatch0064.Qz129c.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;
try destruct v;try discriminate;cbn in Inside;contradiction. }
exists h,out,buf;split;[unfold has_word;rewrite(keeps_local_sound (strlit "mpt") (storage_pass_loop,s)(proj1(proj1(andb_true_iff _ _) MH)) _ _ Run (or_introl eq_refl));cbn[snd];rewrite(lreach_lkeep _ _ _ _ _ MH Tail);exact H|].
exact(normal_region_sound storage_pass_loop first (fun st=>storage_loop_graph st h out(n2w 1)buf)
ProofBatch0064.Qz129c.storage_leaf replay_readers (fun a b=>ProofBatch0064.Qz129c.storage_frame a b h out(n2w 1)buf) Atomic Bind _ Check s t Tail Own Run).
Qed.
End Qz1379.

Module Qz137a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129e Qz129c Qz129b Qz12aa Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1377 Qz869.
Import Qz1379 Qz1366 Qz126e Qz100e Qz123a Qz162 Qz1250 Qz5e3 Qz43b Qz43c Qz434 Qz2f4.
Local Abbreviation alloc_mark:=Qz1366.at_digest_allocation.
Local Definition at_storage_digest (p:prog 64):=match p with
|Call _ f [Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Local Definition digest:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Definition following:=match digest_pass_tail with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Example actual_digest:
inside_mark alloc_mark at_storage_digest replay=true /\List.filter alloc_mark(subs replay)=[digest_pass_tail] /\
List.filter at_storage_digest(subs following)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example digest_heap_checks:
forallb(excluded_entry alloc_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_mark init_only)(functions guestAst)=true /\
excludes_site alloc_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz126a.
Theorem storage_digest_graph_transfer {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->lreach replay en digest caller ->
exists before upper,lreach replay en digest_pass_tail before /\clock caller<clock before /\heap_ptr_at before upper /\
forall h out root sec live kinds region,has_word before(strlit "mpt")h ->witness_path_graph_at before h upper out root sec live kinds ->
witness_paths before(w2n upper)region live kinds ->
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h(heap_next upper(n2w 32))out root sec live kinds /\
witness_paths caller(w2n(heap_next upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct actual_digest as(Check & Marks & NoneAfter).
destruct(lexical_enclosing_site alloc_mark at_storage_digest replay en caller digest Check At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter alloc_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq digest following))before digest caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(D & _)|(a & ls & rt & val & t & Enter & Alloc & _ & Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D & _)|[Direct|(mid & _ & Bad)]];[discriminate D| |].
2:{ assert(In:List.In digest(List.filter at_storage_digest(subs following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(p & u & Edge & _)];[|inversion Edge].
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Visit))as Reach.
destruct digest_heap_checks as(W & I & Init).
destruct(source_selected_heap alloc_mark W I Init eq_refl eq_refl start before digest_pass_tail M B eq_refl Reach)as(base & Hp & _ & Lim & _).
pose proof(path_code _ _ (proj1 M)_ _ Reach)as C.
destruct(checked_scalar_call_argument before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz129d.alloc_decl eq_refl eq_refl)as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as <-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in *;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|]]].
intros h out root sec live kinds region Handle Graph Paths.
destruct(returning_replay_buffer (set_locals ls(dec_clock before)) t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> & Grow & New & _).
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(heap_alloc_return (set_locals ls(dec_clock before)) t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _).
eapply(frame_path_region before _ h base _ out root sec live kinds region (fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
Theorem storage_digest_has_graph {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->replay_path_registry start ->
reached Qz1d.entry_call start replay en ->lreach replay en digest caller ->
exists h hp out root live kinds,has_word caller(strlit "mpt")h /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds.
Proof.
intros M B P S Sites Registry Outer At.
destruct(storage_digest_graph_transfer start en caller M B Outer At)as(before & upper & Path & _ & Hp & After).
destruct(storage_digest_after_pass en before Path)as(first & Start & Run).
destruct(storage_pass_finishes_with_graph start en first before M B P S Sites Registry Outer Start Run)
as(h & out & buf & Handle & hp & root & live & kinds & _ & Graph & Paths & _).
pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg,Hp;rewrite Hg in Hp;injection Hp as <-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H & Updated & _).
do 6 eexists;exact(conj H Updated).
Qed.
End Qz137a.

Module Qz137b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import Qz136f Qz12a0 Qz6ac Qz1a2 Qz5f.
Theorem storage_digest_graph_and_older_words {F}(start en before:state 64 F)ws entryhp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en digest_pass_tail before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
exists st fence h out buf,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\w2n fence<=w2n h /\
has_word before(strlit "mpt")h /\storage_graph_above before h out(n2w 1)buf(N.max(key_workspace_end out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_digest_construction en before At)as(st & pc & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs & _ & _ & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(evaluate_clock _ _ _ _ Done)as End.
cbn[clock set_clock set_locals dec_clock set_var]in *;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence & Fp & _).
destruct(reached_replay_constructor_frontier start en st z storage_handle_binding storage_constructor_args pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp (lreach_reached _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)
as(h & out & root & live & kinds & -> & Hash & Graph & Paths & Rise & Nodes & Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(reached_storage_buffer_region start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hg;change(heap_ptr_at u(heap_next h(n2w 16)))in Hg;change(heap_ptr_at u hp)in Ptr;unfold heap_ptr_at in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as <-.
set(buf:=heap_next h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & Work & Live & _ & _ & _ & _ & _ & _ & _ & Above).
set(low:=N.max(key_workspace_end out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:witness_paths u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(protect_decoded_region u buf h low _ live kinds ltac:(lia) Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:has_word u(strlit "mpt")h)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in *.
assert(Hfirst:has_word first(strlit "mpt")h)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:has_word first(strlit "vbuf")buf)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:storage_graph_above first h out(n2w 1)buf low).
{ exists(heap_next buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _ (Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold has_word;rewrite(keeps_local_sound (strlit "mpt")(storage_pass_loop,first)(proj1(proj1(andb_true_iff _ _)(proj1(proj2 ProofBatch0064.Qz129c.pass_checked)))) _ _ Done (or_introl eq_refl));exact Hfirst.
- split;[exact(storage_pass_keeps_floor start en first before h out buf low M B Sites Outer Visit Hfirst Vfirst (N.le_max_l _ _) Low Cap Bound Own Done)|].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash).
assert(WorkLo:key_workspace_end out<=w2n addr)by(unfold key_workspace_end;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
rewrite(storage_pass_keeps_words start en first before h out buf low addr WorkLo ltac:(unfold low;lia) M B Sites Outer Visit Hfirst Vfirst (N.le_max_l _ _) Low Cap Bound Own Done).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qz12a4.reached_witness_constructor_arenas start st storage_handle_binding storage_constructor_args 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old & fp & sp & Arena & Ord).
unfold heap_ptr_at in Fp;rewrite(proj1 Arena)in Fp;injection Fp as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qz12a4.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(returning_replay_preserves_older_words(set_locals ls(dec_clock st))z old fp sp (ValWord h) Ms Arena Ord Run) addr AddrFloor Old)as Keep.
destruct Alloc as(vs2 & _ & Lookup2 & _).
pose proof(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(allocating_call_memory vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qz137b.

Module Qz137c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1366 Qz129d Qz1290 Qz12b1 Qz12b0 Qz124b Qz1269 Qz89f Qz124d Qz1251 Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Import Qz1379 Qz1366 Qz126e Qz100e Qz123a Qz162 Qz1250 Qz5e3 Qz43b Qz43c Qz434 Qz2f4.
Import Qz137a.
Import Qz126a.
Theorem storage_digest_memory_transfer {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->lreach replay en Qz137a.digest caller ->
exists before upper,lreach replay en digest_pass_tail before /\clock caller<clock before /\heap_ptr_at before upper /\memory caller=memory before /\
forall h out root sec live kinds region,has_word before(strlit "mpt")h ->witness_path_graph_at before h upper out root sec live kinds ->
witness_paths before(w2n upper)region live kinds ->
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h(heap_next upper(n2w 32))out root sec live kinds /\
witness_paths caller(w2n(heap_next upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct Qz137a.actual_digest as(Check & Marks & NoneAfter).
destruct(lexical_enclosing_site Qz1366.at_digest_allocation Qz137a.at_storage_digest replay en caller Qz137a.digest Check At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter Qz1366.at_digest_allocation(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Qz137a.digest Qz137a.following))before Qz137a.digest caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(D & _)|(a & ls & rt & val & t & Enter & Alloc & _ & Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D & _)|[Direct|(mid & _ & Bad)]];[discriminate D| |].
2:{ assert(In:List.In Qz137a.digest(List.filter Qz137a.at_storage_digest(subs Qz137a.following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(p & u & Edge & _)];[|inversion Edge].
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Visit))as Reach.
destruct Qz137a.digest_heap_checks as(W & I & Init).
destruct(source_selected_heap Qz1366.at_digest_allocation W I Init eq_refl eq_refl start before digest_pass_tail M B eq_refl Reach)as(base & Hp & _ & Lim & _).
pose proof(path_code _ _ (proj1 M)_ _ Reach)as C.
destruct(checked_scalar_call_argument before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz129d.alloc_decl eq_refl eq_refl)as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as <-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in *;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[|]]]].
{ destruct(heap_alloc_return (set_locals ls(dec_clock before)) t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _);exact Mem. }
intros h out root sec live kinds region Handle Graph Paths.
destruct(returning_replay_buffer (set_locals ls(dec_clock before)) t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> & Grow & New & _).
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(heap_alloc_return (set_locals ls(dec_clock before)) t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _).
eapply(frame_path_region before _ h base _ out root sec live kinds region (fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
End Qz137c.

Module Qz137d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import alignment.
Import Qz137a Qz132a Qz12d4 Qz1327 Qzd6c.
Import lemmas.
Import Qz137b Qz137c Qz1321 Qz9fd Qz46.
Theorem storage_digest_matching_rows {F}(start en caller:state 64 F)ws entryhp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en Qz137a.digest caller ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st) ->
exists st fence h hp out root live kinds,lreach replay en storage_handle_binding st /\clock caller<clock st /\heap_ptr_at st fence /\
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n fence<=w2n n) /\forall row old,reusable_instance_ready caller hp row ->reusable_instance_ready st fence old ->
table_address row=table_address old ->hi<=w2n(table_address old) ->
forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_digest_memory_transfer start en caller M B Outer At)as(before & top & Path & Time & Hp & Mem & After).
destruct(storage_digest_graph_and_older_words start en before ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Path
(fun st Make Earlier=>Prior st Make ltac:(lia)))as(st & fence & h & out & buf & Make & Earlier & Fp & Hfloor & Handle & (hp & root & live & kinds & _ & Graph & Nodes & Paths & _) & Words).
pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg,Hp;rewrite Hg in Hp;injection Hp as <-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H & Updated & Zone).
assert(NodesAbove:forall n,live n ->w2n fence<=w2n n)by(intros n Nn;specialize(Nodes n Nn);lia).
destruct(proj1(Prior st Make ltac:(lia)))as(base & Fbase & EarlierHp & Cap).
unfold heap_ptr_at in Fp;rewrite Fp in Fbase;injection Fbase as <-.
exists st,fence,h,(heap_next hp(n2w 32)),out,root,live,kinds;split;[exact Make|split;[lia|split;[exact Fp|split;[exact H|split;[exact Updated|split;[exact NodesAbove|]]]]]].
intros row old Current Old Addr Above.
assert(Head:w2n(table_address old)+88<=w2n fence).
{ destruct Old as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
assert(R:reusable_instance_ready caller fence row).
{ apply(matching_row_before_heap caller st _ fence row old Current Old);[|exact Addr].
intros off Cases;rewrite Addr,Mem;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt fence);destruct Cases;lia);destruct Cases;lia. }
apply(fresh_trie_cells_away caller caller fence row h _ out root(n2w 1)live kinds R ltac:(change(w2n sponge_frontier)with 2701132496 in Space;lia) Hfloor (aligned_align _ _) Updated NodesAbove).
intros n Nn K key len Key Len addr Cell;pose proof(proj1(proj2 Zone n Nn K key len Key Len addr Cell))as G;exact(N.le_trans _ _ _ (N.le_max_r _ _) G).
Qed.
End Qz137d.

Module Qz137e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz129b Qz1298 Qz129d Qz1290 Qz12b1 Qz12b0 Qz12ae Qz8cd Qz8c1 Qz124b Qz124a Qz12b7 Qz1269 Qz89f Qz124d Qz1251 Qz5f2 Qz60f Qz7e Qz19d Qz100d Qz17 Qz1d Qz1a3 Qz31f Qz5 Qz3 Qz101c Qz93e Qz1 Qz1247 Qz4b.
Import Qz12bc Qz1299 Qz869 Qzfb8 Qz3a3 Qz129c.
Open Scope N_scope.
Import Qz1365 Qz2ff Qz50.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1367 Qz1366 Qz129e Qz1368 Qz132d Qz1281 Qz436 Qz162 Qzea6 Qz1235 Qz12a4.
Import alignment.
Import Qz137a Qz132a Qz12d4 Qz1327 Qzd6c.
Import lemmas.
Import Qz137b Qz137c Qz1321 Qz9fd.
Import Qz12d7 Qz137d Qze1d.
Theorem storage_digest_with_prior_pair {F}(start en caller:state 64 F)ws entryhp lo hi (cache roots upper:word 64) protect:
w2n upper<=w2n cache ->hi<=w2n cache ->hi<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start 0 ->
saved_pair_words Qz1d.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1d.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en Qz137a.digest caller ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
exists h hp out root live kinds,has_word caller(strlit "mpt")h /\witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,reusable_instance_ready caller hp row ->(table_address row=cache \/table_address row=roots) ->
forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros Cbound Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_digest_matching_rows start en caller ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At
(fun st Make Time=>proj1(Prior st Make Time)))as(st & fence & h & hp & out & root & live & kinds & Make & Time & Fp & Handle & Graph & Nodes & Separated).
destruct(Prior st Make Time)as(_ & base & r & peer & Hp & _ & A & D & _ & _ & R & Q & _).
assert(Bound:w2n upper<=w2n base).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A in Cbound;lia. }
unfold heap_ptr_at in Fp,Hp;rewrite Fp in Hp;injection Hp as <-.
exists h,hp,out,root,live,kinds;split;[exact Handle|split;[exact Graph|split;[intros n In;specialize(Nodes n In);lia|]]].
intros row Current [Addr|Addr];[apply(Separated row r Current (proj1 R));congruence || (rewrite A;exact Cmin)|apply(Separated row peer Current (proj1 Q));congruence || (rewrite D;exact Rmin)].
Qed.
End Qz137e.

Module Qz137f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qz2a0 Qz3 Qz1 Qza23 Qz1a2 Qz17e Qz4d Qz778 Qz7 Qz3fa Qz17 Qz19d Qz7e Qz82e Qz3ac Qz5 Qz89e Qz93.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation root_body:=(function_body guestFn_mpt_root).
Local Abbreviation digest_body:=(function_body guestFn_node_hash).
Local Example replay_hash_decl:
FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(digest_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returning_root_separated_copy {F}(s t:state 64 F) dst ret (frame:state 64 F->Prop):
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall before after, (forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory after a=memory before a) ->
globals after=globals before ->memaddrs after=memaddrs before ->be after=be before ->frame before ->frame after) ->
(forall entry final value handle root,reached root_body s digest_body entry ->
has_word s(strlit "m")handle ->memory s handle=Word root ->root<>n2w 0 ->has_word entry(strlit "node")root ->
entry=set_locals (locals entry)(dec_clock(set_var(strlit "root")(ValWord root)s)) ->
evaluate(digest_body,entry)=(Some(panSem.Return value),final) ->frame s ->frame final) ->
frame s ->evaluate(root_body,s)=(Some(panSem.Return ret),t) ->frame t.
Proof.
intros Code Out Fit Frame Hash Own Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(v & last & Read & _ & Visit & Tail & Outer).
destruct(setter_root_read s v Read)as(handle & root & Handle & Root & ->).
destruct(decide(root=n2w 0))as[Zero|Nonzero].
- subst root;destruct(empty_index_root_around s t handle dst ret Code Handle Root Out Fit Run)
as(Globals & Keep);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);exact(Frame s t Keep Globals D Byte Own).
- set(entry:=set_var(strlit "root")(ValWord root)s)in *.
assert(RootWord:has_word entry(strlit "root")root).
{ unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(NotZero:bool_decide(root=n2w 0)=false).
{ destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
lazymatch type of Tail with evaluate(Seq ?first ?rest,_)=_=>set(test:=first)in * end.
assert(Test:evaluate(test,entry)=(None,entry)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite RootWord;cbn[ValWord asm.word_cmp];rewrite NotZero;reflexivity. }
assert(Path:reached root_body s nonempty_root_hash entry).
{ eapply reached_child;[exact Visit|apply seq_right_run;exact Test]. }
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,Test in Tail.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Path Tail)
as(vs & body & ls & rt & value & z & finish & Args & Found & At & Digest & _ & CopyAt & CopyTail & End).
pose proof(path_code _ _ Code _ _ Path)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C replay_hash_decl Found)as ->.
cbn[extra.OPT_MMAP eval]in Args;rewrite RootWord in Args;injection Args as <-.
unfold lookup_code in Found;rewrite C,replay_hash_decl in Found;destruct (_ && _)%bool in Found;[injection Found as <- _|discriminate Found].
pose proof(Hash _ _ _ handle root At Handle Root Nonzero ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) eq_refl Digest Own)as Oz.
lazymatch type of CopyTail with evaluate(Seq ?copy ?last,?following)=_=>set(after:=following)in *;
destruct(returning_sequence copy last after finish ret eq_refl CopyTail)as(mid & Copy & Ret)end.
destruct(encoding_return mid finish (panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
assert(O:has_word after(strlit "out")dst).
{ unfold after,entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out. }
pose proof(path_code _ _ Code _ _ CopyAt)as Co.
pose proof(Qz3fa.copy_call_range after mid (Var Local(strlit "out")) (Var Local(strlit "h"))
(panLang.Const(n2w 32))dst 32 Co O eq_refl eq_refl Fit Copy)as Keep.
lazymatch type of Copy with evaluate(?call,_)=_=>
pose proof(Qz93.globals_check_sound _ copy_globals_env call eq_refl after mid None Co Copy)as Globals end.
rewrite Outer,End.
apply(Frame z).
+ intros a Low;change(memory mid a=memory after a);apply Keep;exact Low.
+ exact Globals.
+ exact(proj1(evaluate_invariants _ _ _ _ Copy)).
+ exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))).
+ exact Oz.
Qed.
End Qz137f.
