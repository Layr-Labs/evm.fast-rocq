From Candidate Require Import ProofBatch0000 ProofBatch0010 ProofBatch0019 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0040 ProofBatch0003 ProofBatch0042 ProofBatch0005 ProofBatch0016 ProofBatch0006 ProofBatch0043 ProofBatch0014 ProofBatch0012 ProofBatch0025 ProofBatch0038 ProofBatch0029 ProofBatch0021 ProofBatch0041 ProofBatch0034 ProofBatch0024 ProofBatch0007 ProofBatch0011 ProofBatch0032 ProofBatch0026 ProofBatch0020 ProofBatch0022 ProofBatch0030 ProofBatch0031 ProofBatch0035 ProofBatch0036 ProofBatch0027 ProofBatch0023 ProofBatch0039 ProofBatch0028 ProofBatch0008 ProofBatch0013 ProofBatch0017 ProofBatch0015 ProofBatch0037 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require FunctionalExtensionality.
From Galette.HOL.src.list.src Require list.

Module Qz880.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Theorem returned_stored_database {F}(s t:state 64 F)si off n tab st pad out a p ls rt ret:
mapped s ->has_word s(strlit "si")si ->gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->
heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
Qz81.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\memory t a=memory s a /\exists cap keys nodes order,2*n+2<=cap<=4294967296 /\node_database_index t tab keys nodes order cap n.
Proof.
intros M Si Cell Small Hp Range Al St Pad Out As Ap S P O Lo (vs & Args & Look & Fuel) Run.
cbn [witness_database_args extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")off)) as[arr|] eqn:A;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(base & ->).
destruct(eval s(header_load(strlit "si")(off+8))) as[v|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ B) as(cnt & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8)) Si) B) as Match.
change(gas_cell s si(off+8)=panSem.Word cnt) in Match;rewrite Cell in Match;injection Match as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations)) in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst p ls rt.
lazymatch type of Run with evaluate(_,?entry)=_=>set(en:=entry) in * end.
exact(returned_witness_database en t tab n base st pad out a ret M Hp Range Al eq_refl Small eq_refl St Pad Out As Ap S P O Lo Run).
Qed.
End Qz880.

Module Qz881.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Definition database_floor_table:=List.fold_left add_arena_routine (List.map strlit
["memzero";"keccak_f1600";"keccak_absorb_block";"keccak256"])table_floor_env.
Lemma database_return_floor {F}(s t:state 64 F)low ret:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros M Floor Run;refine(credit_check_sound _ (unrelated_heap_floor low) database_floor_table _
(function_body guestFn_nodedb_build) _ s t _ M Floor Run Logic.I).
- exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (table_floor_env_sound low)).
- vm_compute;reflexivity.
Qed.
Definition database_workspace {F}(s:state 64 F)low st pad out:=
guest_arenas s /\allocated_through low(globals s) /\
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out).
Theorem database_workspace_return {F}(s t:state 64 F)low st pad out args p ls rt ret key:
mapped s ->database_workspace s low st pad out ->
Qz81.entry_call s(strlit "nodedb_build")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
database_workspace (set_var key ret(set_locals(locals s)t)) low st pad out.
Proof.
intros M (A & Floor & St & Pad & Out) (vs & Args & L & _) Run.
rewrite(proj1 M) in L;pose proof(database_preserves_arenas vs p ls rt L (dec_clock s) t ret M A Run) as At.
pose proof L as D;unfold lookup_code in D;rewrite(proj2(proj2 database_declarations)) in D;destruct(_ && _)%bool in D;[|discriminate D].
injection D as P _ _;subst p.
assert(G:forall k,call_global_check k(preserves_key k 6)(function_body guestFn_nodedb_build)=true ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) _ K (set_locals ls(dec_clock s)) t _ (proj1 M) Run). }
split;[exact At|];split;[exact(database_return_floor (set_locals ls(dec_clock s)) t low ret M Floor Run)|].
cbn [set_var set_locals globals].
rewrite(G (strlit "keccak_st") eq_refl),(G (strlit "keccak_pad") eq_refl),(G (strlit "mpt_hash_scratch") eq_refl);auto.
Qed.
End Qz881.

Module Qz882.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Theorem database_record_frame {F}(s t:state 64 F)si off n low high st pad out key p ls rt ret:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=low ->w2n pad+136<=low ->w2n out+32<=low ->
Qz81.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
let b:=set_var key ret(set_locals(locals s)t) in
mapped b /\database_workspace b high st pad out /\
(forall a,low<=w2n a ->w2n a+8<=high ->memory b a=memory s a) /\
(forall k,k<>key ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
Proof.
intros M W Si V Small As Ap S P O Site Run b.
split;[exact(mapped_preserved _ _ _ _ Run M)|].
split;[exact(database_workspace_return s t high st pad out _ p ls rt ret key M W Site Run)|].
split.
- intros a L H;destruct W as((tab & fp & sp & (Hp & _) & Base & Limit & A & B & C & Al & _) & (hp & Ptr & End & Cap) & St & Pad & Out).
rewrite Hp in Ptr;injection Ptr as <-;apply aligned_iff in Al.
exact(proj1(proj2(returned_stored_database s t si off n tab st pad out a p ls rt ret M Si V Small Hp
(conj Base Cap) Al St Pad Out As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Site Run))).
- intros k Ne;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz882.

Module Qz883.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Import Qz882 Qz77f Qz7c5 Qz44a Qz318.
Definition code_database_tail:=match database_call_site(strlit "codedb") with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example database_bindings_shape:database_call_site(strlit "nodedb")=
DecCall(strlit "nodedb")One(strlit "nodedb_build")(witness_database_args 40)
(DecCall(strlit "codedb")One(strlit "nodedb_build")(witness_database_args 56)code_database_tail).
Proof. reflexivity. Qed.
End Qz883.

Module Qz884.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz6a3 Qz41a Qz7.
Definition old_cell_tail {F}(p:prog 64):=forall(s t:state 64 F)(a:word 64) ret,mapped s ->
allocated_through(w2n a+8)(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma allocate_field_tail {F} key size p:key<>strlit "heap_ptr" ->size<dimword 64 ->
@field_tail_safe F key p ->@old_cell_tail F(Seq(allocate_global_bytes key size)p).
Proof.
intros NotHeap Small Tail s t a ret M Floor E;destruct(returning_sequence (allocate_global_bytes key size) p s t ret eq_refl E) as(u & Do & End).
destruct Floor as(hp & Hp & Low & Hi).
destruct(allocate_global_layout s u key size hp (proj1 M) Hp Hi Small Do) as(Room & High & Al & G).
assert(New:allocated_through(w2n a+8)(globals u)).
{ exists(heap_next hp(n2w size));split;[rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence|lia]. }
rewrite(Tail u t a hp ret (mapped_preserved _ _ _ _ Do M) New
ltac:(rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence) Low Hi End).
exact(allocated_call_safe Global key (strlit "alloc") _ (or_intror eq_refl) s u a M (ex_intro _ hp(conj Hp(conj Low Hi))) Do).
Qed.
Lemma old_cell_field_tail {F} key p:@old_cell_tail F p ->@field_tail_safe F key p.
Proof. intros Tail s t a ptr ret M F0 K L Hi E;exact(Tail s t a ret M F0 E). Qed.
Lemma bind_field_table {F} key name sh args p:
call_global_check key(preserves_key key 6)(function_body guestFn_htab_new)=true ->
@field_tail_safe F key p ->@field_tail_safe F key(DecCall name sh(strlit "htab_new")args p).
Proof.
intros Check Tail s t a ptr ret M Floor K L Hi Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & tab & z & y & _ & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as P _ _;subst pc.
set(en:=set_locals ls(dec_clock s)) in *;set(b:=set_var name tab(set_locals(locals s)z)) in *.
pose proof(table_run_floor en z (function_body guestFn_htab_new) _ (w2n a+8) eq_refl M Floor Call (or_intror(ex_intro _ _ eq_refl))) as Fz.
pose proof(full_globals_sound key _ (preserves_key_sound key 6) _ Check en z _ (proj1 M) Call) as G.
change(memory y a=memory s a);rewrite(Tail b y a ptr ret (mapped_preserved _ en _ _ Call M) Fz
ltac:(change(FLOOKUP(globals z)key=Some(ValWord ptr));rewrite G;exact K) L Hi Body).
destruct Floor as(hp & Hp & Below & Cap);exact(constructor_heap_prefix en z hp _ M Hp Cap Call a Below).
Qed.
Definition root_binding:=match function_body guestFn_state_init with Seq _ (Seq _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition world_state_fields:=match root_binding with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example world_state_unchanged_by_tables:List.forallb(entry_ok(strlit "ws")field_constructors)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem world_state_fields_preserve_input {F}:@field_tail_safe F(strlit "ws")world_state_fields.
Proof.
unfold world_state_fields,root_binding,function_body;cbn [guestFn_state_init body].
apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply field_cell_store;reflexivity|].
apply bind_field_table;[reflexivity|].
apply field_tail_sequence;[reflexivity|vm_compute;reflexivity|exact world_state_unchanged_by_tables|reflexivity|apply field_cell_store;reflexivity|].
apply old_cell_field_tail;apply(allocate_field_tail (strlit "bs")80 block_state_fields);[discriminate|reflexivity|exact block_state_fields_preserve_input].
Qed.
End Qz884.

Module Qz885.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c.
Import Qz64 Qzb1 Qzad Qza7 Qz66 Qz60 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qzac Qz99 Qz98 Qza8 Qzca Qz63 Qz65.
Import Qzf0.
Import Qzf5 Qz356.
Import Qz358 Qz34f.
Import Qz156 Qz9f Qz40 Qz9d.
Import lemmas.

Definition install_root_hash : prog 64 :=
DecCall (strlit "h") One (strlit "alloc") [panLang.Const (n2w 32)]
(Seq (copy_call (Var Local (strlit "h")) (Var Local (strlit "root_hash")) (panLang.Const(n2w 32)))
(panLang.Store (increment (strlit "nd") (n2w 24)) (Var Local(strlit "h")))).



Lemma install_root_hash_preserves {F} (s t:state 64 F) hp fp sp root a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(install_root_hash,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite (proj1 M) in L.
destruct(alloc_array_call (n2w 32) pc ls rt (dec_clock s) z hp fp sp v (proj1 M) P O L Run)
as (-> & Room & Pt & Ot & Mem).
destruct(seq_done _ _ _ _ Body) as (mid & Copy & Store).
set(start:=set_var (strlit "h") (ValWord hp) (set_locals (locals s) z)) in *.
assert(H:has_word start (strlit "h") hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Run M)).
change(w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
destruct(copy_call_range start mid (Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)) hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp (n2w 32)));lia) Copy) as (Loc & Preserve).
assert(R':has_word mid (strlit "nd") root) by (unfold has_word;rewrite Loc;exact R).
assert(H':has_word mid (strlit "h") hp) by (unfold has_word;rewrite Loc;exact H).
destruct(stored_word mid u _ (Var Local(strlit "h")) _ _ (increment_eval _ _ _ _ R') H' Store) as (_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by (left;exact Below).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz885.

Module Qz886.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c.
Import Qz64 Qzb1 Qzad Qza7 Qz66 Qz60 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qzac Qz99 Qz98 Qza8 Qzca Qz63 Qz65.
Import Qzf0.
Import Qzf5 Qz356.
Lemma mpt_wrapper_heap {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->return_cell s (function_body guestFn__decode_witness_node_mpt) a (memory s a).
Proof.
intros M P O Fit Away v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_heap entry hp fp sp a M P O Fit Away _ _ Run) end.
Qed.

Lemma witness_node_old_heap {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit Away.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(mpt_wrapper_heap entry hp fp sp a M Ptr Ord Fit Away _ _ Run) as Kept end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qz886.

Module Qz887.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c.
Import Qz64 Qzb1 Qzad Qza7 Qz66 Qz60 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qzac Qz99 Qz98 Qza8 Qzca Qz63 Qz65.
Import Qzf0.
Import Qzf5 Qz356.
Import Qz358 Qz34f.
Import Qz885 Qz359 Qz886 Qz96.
Definition cache_if : prog 64 := If (Cmp NotEqual (Var Local(strlit "nd")) (panLang.Const(n2w 0))) install_root_hash panLang.Skip.
Lemma cache_return_cell {F} (s t:state 64 F) hp fp sp root a v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> w2n a+8<=w2n hp -> a<>(root+n2w 24)%w ->
evaluate(Seq cache_if (panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall (u z:state 64 F) w,evaluate(cache_if,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(falls_through_sound cache_if eq_refl _ _ _ R). }
destruct(seq_return_after _ _ _ _ _ Fall E) as (mid & Prefix & Ret).
apply return_local_state in Ret;subst t;change(memory mid a=memory s a).
unfold cache_if in Prefix;rewrite evaluate_eqn in Prefix;cbn [evaluate_body] in Prefix.
destruct(eval s _) as [[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(install_root_hash_preserves s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem public_decoder_old_heap {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n a+8<=w2n hp -> a<>(n2w 0+n2w 24)%w ->memory t a=memory s a.
Proof.
intros M P O E Fit Away.
assert(Low:w2n a<w2n fp) by (destruct O as (_ & A & B & _);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:Qz90.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj1(proj2(proj2(proj2 Post))))) a Low).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
pose proof(witness_node_old_heap node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit Away) as Keep.
destruct(witness_node_root node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit Away) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Nd:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(cache_return_cell start u2 h fp sp root a v (mapped_preserved _ _ _ _ R2 M1) Pt Ot Nd ltac:(lia) Other Cache) as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(proj2(proj2 Below) a Low).
Qed.


Import lemmas.
End Qz887.

Module Qz888.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz18 Qz63 Qz4f Qz67 Qz95 Qz9a Qz8f Qz8e Qz90 Qza2 Qza3.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Qz3 Qza4 Qz8c Qz4a Qz51 Qz50 Qz99 Qza5 Qz62.
Import Ast.
Import Parameters.
Import Qz4d Qzaa Qza9 Qz6c.
Import Qz64 Qzb1 Qzad Qza7 Qz66 Qz60 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qzac Qz99 Qz98 Qza8 Qzca Qz63 Qz65.
Import Qzf0.
Import Qzf5 Qz356.
Import Qz358 Qz34f.
Import Qz885 Qz359 Qz886 Qz96.
Import Qz887 Qz5ba Qz3ab Qz19e Qz76 Qz334 Qz4a Qz159.
Theorem public_decoder_heap_floor {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
allocated_through(w2n hp)(globals t).
Proof.
intros M P O E.
assert(Fit:w2n(n2w 0:word 64)+8<=w2n hp) by(destruct O as(L & _);change(2701131776<=w2n hp) in L;change(8<=w2n hp);lia).
assert(Away:(n2w 0:word 64)<>(n2w 0+n2w 24)%w) by discriminate.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:Qz90.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
destruct Post as(_ & Os & (Hz & _) & _);exists hp;split;[exact Hz|destruct Os as(_ & Cap & _);split;[lia|exact Cap]].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
destruct(witness_node_root node_entry parsed hp fp sp nd (n2w 0) M1 P1 O1 R2 Fit Away) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Floor:allocated_through(w2n hp)(globals start)).
{ exists h;split;[exact(proj1 Pt)|destruct Ot as(_ & Cap & _);split;[exact Rise|exact Cap]]. }
exact(table_run_floor start u2 (Seq cache_if(panLang.Return(Var Local(strlit "nd")))) _ (w2n hp) eq_refl (mapped_preserved _ node_entry _ _ R2 M1) Floor Cache (or_intror(ex_intro _ _ eq_refl))).
Qed.
End Qz888.

Module Qz889.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz6a3 Qz41a Qz7.
Import Qz884 Qz887 Qz888 Qz63 Qz51 Qz19a Qz318 Qz280 Qz150.
Definition world_entry_tail {F}(p:prog 64):=forall(s t:state 64 F)a ptr ret,mapped s ->guest_arenas s ->
sourceBase<=w2n a ->allocated_through(w2n a+8)(globals s) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ptr) ->
w2n a+8<=w2n ptr ->w2n ptr<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Example decoder_keeps_ws:
List.forallb(entry_ok(strlit "ws")outside_state_init)(functions guestAst)=true /\
keeps_key(strlit "ws")outside_state_init(function_body guestFn_decode_witness_to_mpt)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma decoded_world_entry {F}:@world_entry_tail F root_binding.
Proof.
intros s t a ptr ret M (hp & fp & sp & P & O) Base Floor Ws L Hi Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & mid & z & _ & Look & Call & Body & ->).
assert(D:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
lazymatch type of Body with evaluate(_,?zz)=_=>set(b:=zz) in * end.
destruct Floor as(h & H & Fit & Cap);rewrite(proj1 P) in H;injection H as <-.
destruct(public_decoder_heap_floor en mid hp fp sp v M P O Call) as(next & Hn & Ge & Top).
assert(Not:a<>(n2w 0+n2w 24)%w) by(intro Eq;rewrite Eq in Base;change(2701131776<=24) in Base;lia).
pose proof(public_decoder_old_heap en mid hp fp sp v a M P O Call Fit Not) as Saved.
destruct decoder_keeps_ws as(Closed & Check).
pose proof(run_keeps_key _ _ Closed (_,en) (proj1 M) Check _ _ Call) as G.
change(memory z a=memory s a);rewrite(world_state_fields_preserve_input b z a ptr ret (mapped_preserved _ en _ _ Call M)
ltac:(exists next;split;[exact Hn|lia]) ltac:(change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ptr));rewrite G;exact Ws) L Hi Body);exact Saved.
Qed.
Lemma world_entry_store {F} w e tail:w2n w<128 ->@world_entry_tail F tail ->
@world_entry_tail F(Seq(Store(global_field(strlit "ws")w)e)tail).
Proof.
intros Small Next s t a ptr ret M A Base Floor Ws L Hi E.
set(h:=Store(global_field(strlit "ws")w)e) in *.
destruct(returning_sequence h tail s t ret eq_refl E) as(u & Put & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(_ & G).
assert(Au:guest_arenas u) by(destruct A as(hp & fp & sp & P & Ord);exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact P|exact Ord]).
rewrite(Next u t a ptr ret (mapped_preserved _ _ _ _ Put M) Au Base ltac:(rewrite G;exact Floor) ltac:(rewrite G;exact Ws) L Hi End).
exact(field_cell_store (strlit "ws") w e Small s u a ptr M Floor Ws L Hi Put).
Qed.
Theorem state_init_preserves_input {F}(s t:state 64 F)a ret:
mapped s ->guest_arenas s ->sourceBase<=w2n a ->allocated_through(w2n a+8)(globals s) ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M A Base Floor Run.
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) _ s t ret eq_refl Run) as(u & Alloc & Tail).
destruct Floor as(hp & Hp & Low & Hi).
destruct(allocate_global_layout s u _ 40 hp (proj1 M) Hp Hi eq_refl Alloc) as(Room & High & Al & G).
assert(Au:guest_arenas u) by(exact(allocate_world_state s u M A Alloc)).
assert(Next:@world_entry_tail F(Seq(Store(global_field(strlit "ws")(n2w 0))(Var Local(strlit "nodedb")))
(Seq(Store(global_field(strlit "ws")(n2w 8))(Var Local(strlit "state_root")))
(Seq(Store(global_field(strlit "ws")(n2w 16))(Var Local(strlit "codedb")))root_binding)))) by(repeat apply world_entry_store;try reflexivity;exact decoded_world_entry).
rewrite(Next u t a hp ret (mapped_preserved _ _ _ _ Alloc M) Au Base ltac:(exists(heap_next hp(n2w 40));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|lia])
ltac:(rewrite G,!FLOOKUP_UPDATE;reflexivity) Low Hi Tail).
exact(allocated_call_safe Global (strlit "ws")(strlit "alloc") _ (or_intror eq_refl) s u a M (ex_intro _ hp(conj Hp(conj Low Hi))) Alloc).
Qed.
End Qz889.

Module Qz88a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d3 Qz2c5 Qz309 Qze0 Qz81 Qz5 Qz1 Qz3 Qz8c Qz50 Qzde Qz68 Qz4d Qz4a Qz51 Qz40 Qz30f.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition resume_path {F} (caller:state 64 F):=caller_path frame_start_mark frame_start_leaf caller.
Lemma resume_store_frame {F} fields (caller s:state 64 F) rec (child:word 64):
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n child ->
(forall off key,List.In (off,key) fields ->off<104 /\exists w,has_word s key w) ->
resume_path caller (fill_resume fields) s ->
globals caller=globals s /\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
revert s;induction fields as [|[off key] fields IH];intros s Rec Sep Keys P.
- pose proof(marked_state frame_start_mark frame_start_leaf caller s eq_refl P) as ->;auto.
- destruct(follow_sequence frame_start_mark frame_start_leaf caller s (Store (gas_addr(strlit "cur_cont") off) (Var Local key)) (fill_resume fields) eq_refl P) as (u & Put & Tail).
destruct(Keys off key (or_introl eq_refl)) as (Bound & w & W).
destruct(stored_word s u _ (Var Local key) _ w (gas_address_eval _ _ _ _ Rec) W Put) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (L & G).
destruct(IH u ltac:(rewrite G;exact Rec) Sep ltac:(intros i k I;destruct(Keys i k (or_intror I)) as [B [v V]];split;[exact B|exists v;unfold has_word;rewrite L;exact V]) Tail) as [Global Mem].
split;[exact(eq_trans Global G)|intros a Hi;rewrite Mem by exact Hi;apply Other].
intro Eq;subst a;rewrite frame_slot_offset in Hi by (pose proof(w2n_lt child);lia);lia.
Qed.

Lemma skip_resume_path {F} (caller s:state 64 F) q:
resume_path caller (Seq panLang.Skip q) s ->resume_path caller q s.
Proof.
intro P;destruct(follow_sequence frame_start_mark frame_start_leaf caller s panLang.Skip q eq_refl P) as (u & E & Rest).
rewrite evaluate_eqn in E;injection E as <-;exact Rest.
Qed.
Lemma resume_binding {F} (caller s:state 64 F) k sh f args q:
resume_path caller (DecCall k sh f args q) s ->
exists pc ls rt v mid,entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh /\
resume_path caller q (set_var k v(set_locals(locals s)mid)).
Proof. intros P;inversion P;subst;try discriminate;eauto 10. Qed.

Lemma return_state {F} (s t:state 64 F) e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) in |- *;[destruct(_<=?_)|];congruence. Qed.
Lemma setup_caller_frame {F} (caller s:state 64 F) rec (child:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n child ->scalar_locals s (strlit "csnap"::resume_args) ->
resume_path caller after_open s ->
globals caller=globals s /\forall a,w2n child<=w2n a ->memory caller a=memory s a.
Proof.
intros C Rec Sep Keys P.
pose proof(skip_resume_path caller s _ (skip_resume_path caller s _ P)) as Snap.
destruct(resume_binding caller s (strlit "snapshot") One (strlit "state_snapshot") [] (fill_resume resume_fields) Snap) as (pc & ls & rt & v & mid & (vs & Args & Look & Clock) & Run & Sh & Path).
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
assert(Fn:lookup_code guest_table (strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with |-context[bool_decide ?P] => assert(T:bool_decide P=true) by (apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite C,Fn in Look;injection Look as <- <- <-.
pose proof(return_state _ _ _ _ Run) as End;subst mid.
destruct v as [[w]|fs|ty fs];try discriminate Sh.
match type of Path with resume_path _ _ ?st=>set(u:=st) in * end.
refine(resume_store_frame resume_fields caller u rec child Rec Sep _ Path).
intros off key In;cbn [resume_fields List.In] in In.
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;split;try (vm_compute;reflexivity).
all:try solve [exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all: lazymatch goal with |-exists _,has_word _ ?k _ =>destruct(Keys k ltac:(cbn [resume_args List.map List.In];intuition)) as (x & X);exists x end;
unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
Qed.
End Qz88a.

Module Qz88b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz88a Qz1d3 Qz3dc Qz312 Qz2c5 Qz309 Qze0 Qz81 Qz5 Qz1 Qz3 Qz8c Qz50 Qzde Qz68 Qz4d Qz4a Qz51 Qz40 Qz30f Qz18 Qz2c4 Qzf3 Qz2c2 Qzd4 Qz2b6 Qzf6 Qz8f Qzed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma fallthrough_raise_guard {F} g tag e (s t:state 64 F):
evaluate(If g (Raise tag e) panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as [[[w]|vs|nm vs]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn [evaluate_body];[|congruence].
destruct(FLOOKUP _ _),(eval s e);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.

Definition child_depth_check:=match function_body guestFn_start_child with Dec _ _ _ (Seq _ (Seq g _))=>g|_=>panLang.Skip end.
Definition open_child_call:prog 64:=panLang.Call (Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Definition child_after_prelude:=Seq child_depth_check (Seq panLang.Skip (Seq open_child_call after_open)).



Import Qzf2 Qz2b6.
End Qz88b.

Module Qz88c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2.
Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dd Qz2dc Qz17b Qz17a Qz16f Qz81 Qz8f.
Import Qz325 Qz2b2.
Import Qz488.
Import Qz55.
Fixpoint is_raise_guard (p:prog 64):bool:=match p with
|panLang.Skip|Raise _ _=>true|If _ l r=>is_raise_guard l && is_raise_guard r|_=>false end.
Lemma raise_guard_completed {F} p:is_raise_guard p=true ->forall(s t:state 64 F) r,
evaluate(p,s)=(r,t) ->completed r ->r=None /\t=s.
Proof.
induction p;cbn [is_raise_guard];intros H st t r E Good;try discriminate H.
- rewrite evaluate_eqn in E;injection E as <- <-;auto.
- apply andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as[[[w]| | ]|];try solve[injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad].
destruct(negb _);[exact(IHp1 A _ _ _ E Good)|exact(IHp2 B _ _ _ E Good)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval st e);try destruct(_ && _)%bool;injection E as <- <-;destruct Good as[Bad|[x Bad]];discriminate Bad.
Qed.
Lemma after_raise_guards {F} p q(s t:state 64 F) ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(q,s)=(Some(panSem.Return ret),t).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|] u] eqn:Body.
- injection E as -> ->;destruct(raise_guard_completed p H _ _ _ Body (or_intror(ex_intro _ ret eq_refl))) as(Bad & _);discriminate.
- destruct(raise_guard_completed p H _ _ _ Body (or_introl eq_refl)) as(_ & ->);exact E.
Qed.
Lemma raise_guard_passed {F} p q(s t:state 64 F) ret:is_raise_guard p=true ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(None,s).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[o|]u] eqn:B.
- injection E as -> ->;destruct(raise_guard_completed p H _ _ _ B (or_intror(ex_intro _ ret eq_refl))) as(Bad & _);discriminate.
- destruct(raise_guard_completed p H _ _ _ B (or_introl eq_refl)) as(_ & ->);reflexivity.
Qed.
Definition create_deposit_tail:=match function_body guestFn_create_finish with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
End Qz88c.

Module Qz88d.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7c5 Qz77f Qz318 Qze3 Qza Qz2ac Qz171 Qz44a Qz4f9.
Import Qz7cb Qzd4 Qz1c5 Qz1c4 Qz362.
Import Qz7cd Qz88b Qz8c Qz88c Qz4c.


Definition payload_gas_suffix := match headers_after with
|Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))))=>tail|_=>panLang.Skip end.


Definition array_suffix {F}(a b:prog 64)(s:state 64 F) p u:
code s=guest_table -> excludes_site transaction_array_mark outside_array_callers a=true ->
reached(Seq a b)s p u -> transaction_array_mark p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
End Qz88d.

Module Qz88e.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz6a3 Qz41a Qz7.
Import Qz884 Qz887 Qz888 Qz63 Qz51 Qz19a Qz318 Qz280 Qz150.
Import Qz2ac Qz889 Qz19e Qze0 Qz320 Qz2e9 Qzfc Qz55 Qz81 Qz76.
Definition public_root_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "decode_witness_to_mpt")|_=>false end.
Definition block_setup_env(f:funname):=sstore_effects f ||setup_arena_env f.
Lemma block_setup_env_sound {F}:@arena_env F block_setup_env.
Proof. intros f H;unfold block_setup_env in H;apply orb_true_iff in H as[V|V];[exact(sstore_effects_sound f V)|exact(setup_arena_checked f V)]. Qed.
Theorem state_init_allocation_floor {F}(s t:state 64 F)low ret:
mapped s ->guest_arenas s ->allocated_through low(globals s) ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
guest_arenas t /\allocated_through low(globals t).
Proof.
intros M A Floor Run;split.
- exact(arena_check_sound _ block_setup_env_sound (function_body guestFn_state_init) ltac:(vm_compute;reflexivity) s t _ M A Run Logic.I).
- set(root:=function_body guestFn_state_init) in *.
assert(Q:prefix_target public_root_mark [] root=Some root_binding) by reflexivity.
destruct(checked_prefix_path _ _ _ _ Q root s s t ret (reached_root _ _) Run) as(b & last & Trace & Site & Loc & E).
destruct(before_mark_state _ _ _ _ _ Trace) as(pre & Cut & Data).
set(prefix:=before_mark public_root_mark root) in *.
pose proof(table_run_floor s pre prefix _ low ltac:(vm_compute;reflexivity) M Floor Cut (or_introl eq_refl)) as F0.
pose proof(arena_check_sound _ setup_arena_checked prefix ltac:(vm_compute;reflexivity) s pre _ M A Cut Logic.I) as Ap.
pose proof(f_equal snd Data) as G;change(globals pre=globals b) in G.
destruct Ap as(hp & fp & sp & Ptr & Ord);unfold arena_pointers in Ptr;rewrite G in Ptr,F0.
destruct F0 as(h & H & Bound & Cap);rewrite(proj1 Ptr) in H;injection H as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Trace _ _ E) as(z & Whole & Keep);rewrite Run in Whole;injection Whole as <-.
pose proof(f_equal snd Keep) as EndG;change(globals t=globals last) in EndG;rewrite EndG.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & mid & end_ & _ & Look & Call & Body & ->).
pose proof(path_mapped _ _ _ _ M Site) as Mb.
assert(D:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct(public_decoder_heap_floor en mid hp fp sp v Mb Ptr Ord Call) as(h & Hp & Lo & Top).
lazymatch type of Body with evaluate(_,?st)=_=>set(b1:=st) in * end.
assert(Available:allocated_through low(globals b1)) by(exists h;split;[exact Hp|lia]).
exact(table_run_floor b1 end_ world_state_fields _ low ltac:(vm_compute;reflexivity) (mapped_preserved _ en _ _ Call Mb) Available Body (or_intror(ex_intro _ _ eq_refl))).
Qed.
End Qz88e.

Module Qz88f.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Import Qz882 Qz77f Qz7c5 Qz44a Qz318.
Import Qz883 Qz889 Qz8f Qz7 Qz88d Qz1e.
Definition after_state_setup:=match code_database_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition state_setup_args:=[Var Local(strlit "nodedb");header_load(strlit "parent")32;Var Local(strlit "codedb")].
Example state_setup_shape:code_database_tail=Seq(discard "state_init" state_setup_args)after_state_setup.
Proof. reflexivity. Qed.
Import Qz88e.
End Qz88f.

Module Qz890.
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
Import Qz6ad Qz876 Qz877 Qz1e Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Example initialized_tail_parent:sole_parent tail_marker init_and_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example initialize_then_tail_shape:
init_and_tail=Seq(Call(Some(None,None))(strlit "state_init")state_setup_args)initialized_attempt_tail.
Proof. reflexivity. Qed.
Lemma returned_discard_has_clock {F} f args (s t:state 64 F):
evaluate(Call(Some(None,None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate].
rewrite Z in E;discriminate.
Qed.
Local Opaque initialized_attempt_tail init_and_tail guest_table evaluate.
End Qz890.

Module Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Lemma assigned_call_clock {F} key f args (s t:state 64 F):
evaluate(Call(Some(Some(Local,key),None))f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[p[ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem creation_frame_exit {F} (s t:state 64 F) out frame:
code s=guest_table ->has_word s(strlit "out")out ->evaluate(create_branch,s)=(None,t) ->
has_word t(strlit "frame")frame ->
exists entry mid,reached create_branch s (function_body guestFn_process_create_message) entry /\
evaluate(function_body guestFn_process_create_message,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word t(strlit "out")out /\memory t=memory mid.
Proof.
intros C O E Fm;rewrite creation_shape in E;pose proof E as Orig.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & b & ls & rt & v & z & u & Args & Look & Body & Tail & ->).
set(after:=set_var (strlit "dep") v(set_locals(locals s)z)) in *.
assert(Entry:Qz81.entry_call s(strlit "account_deployable")deploy_arguments b ls rt).
{ exists vs;split;[exact Args|split;[exact Look|intro Z;rewrite evaluate_eqn in Orig;cbn [evaluate_body] in Orig;rewrite Args,Look,Z in Orig;discriminate]]. }
assert(Shapes:shape_of v=One /\shape_of v=rt).
{ rewrite evaluate_eqn in Orig;cbn [evaluate_body] in Orig;rewrite Args,Look in Orig;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Body in Orig;destruct(_ && _)%bool eqn:V;[|discriminate];apply Bool.andb_true_iff in V as (A & B);apply bool_decide_spec in A,B;auto. }
destruct(seq_done _ _ _ _ Tail) as (a & Cond & Call).
assert(Eq:a=after).
{ rewrite evaluate_eqn in Cond;cbn [evaluate_body] in Cond;destruct(eval after collision_guard) as [[[w]| |]|];try discriminate Cond.
destruct(negb(bool_decide(w=n2w 0)));[exfalso;exact(ends_path_sound collision_stores eq_refl _ _ Cond)|].
rewrite evaluate_eqn in Cond;injection Cond;auto. }
subst a;destruct(assignment_call _ _ _ _ _ Call) as (vals & p & binds & sh & ret & m & A & L & Run & ->).
assert(Ca:code after=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C)).
assert(D:FLOOKUP guest_table(strlit "process_create_message")=Some([(strlit "msg",One)],(function_body guestFn_process_create_message,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ca D L) as ->.
unfold has_word,leave_local in Fm;cbn [set_locals locals] in Fm;rewrite FLOOKUP_pan_res_var_thm in Fm;cbn [set_var set_locals locals] in Fm;rewrite FLOOKUP_UPDATE in Fm;injection Fm as ->.
exists(set_locals binds(dec_clock after)),m;split.
- rewrite creation_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply continuation_run;[exact Entry|exact Body|exact(proj1 Shapes)|exact(proj2 Shapes)]]|apply seq_right_run;exact Cond]|].
unfold creation_call;eapply(called_run _ _ _ _ _ binds sh);exists vals;split;[exact A|split;[exact L|]].
exact(assigned_call_clock _ _ _ _ _ Call).
- split;[exact Run|split;[|reflexivity]]. apply leave_word;[discriminate|].
unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
Qed.
End Qz891.

Module Qz892.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Theorem ordinary_route_marks {F} (s t:state 64 F) rv :
code s=guest_table ->eval s route_guard=Some(ValWord(n2w 0)) ->
evaluate(route_site,s)=(Some(panSem.Return rv),t) ->
exists entry mid out frame,has_word s(strlit "out")out /\reached route_site s process_body entry /\
evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,gas_cell mid frame 208=panSem.Word scratch ->
gas_cell mid frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->output_marks t out scratch rv.
Proof.
intros C Guard E;rewrite(proj2 wrapper_route) in E.
set(sel:=If route_guard create_branch process_call).
assert(Route:evaluate(sel,s)=evaluate(process_call,s)) by (unfold sel;rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite Guard;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;fold sel in E;rewrite Route in E.
destruct(evaluate(process_call,s)) as [[r|] u] eqn:Call.
{ injection E as -> ->;exfalso;exact(Qzf0.falls_through_sound process_call eq_refl _ _ _ Call). }
destruct(assignment_call _ _ _ _ _ Call) as (vs & p & ls & rt & ret & mid & Args & Look & Exec & ->).
assert(D:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(Clock:clock s<>0) by (intro Z;unfold process_call in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;rewrite Args,Look,Z in Call;discriminate Call).
set(entry:=set_locals ls(dec_clock s)) in *;set(post:=set_var(strlit "frame")ret(set_locals(locals s)mid)) in *.
destruct(result_pointers post t rv E) as (out & frame & Out & Frame).
assert(Ret:ret=ValWord frame) by (unfold post,has_word in Frame;cbn [set_var set_locals locals] in Frame;rewrite FLOOKUP_UPDATE in Frame;injection Frame as Eq;exact Eq).
subst ret.
assert(Reach:reached route_site s process_body entry).
{ rewrite(proj2 wrapper_route);eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ process_body ls rt);exists vs;auto. }
exists entry,mid,out,frame;split;[exact Out|split;[exact Reach|split;[exact Exec|]]].
intros scratch saved S A Sep Align Safe.
exact(completed_message_marks post t out frame scratch saved rv (eq_trans(evaluate_code_invariant _ _ _ _ Exec) C) Out Frame S A Sep Align Safe E).
Qed.
End Qz892.

Module Qz893.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz892 Qz602 Qz1e Qz4f Qz4a.
Import SourceSemantics.
Import HostMemory.
Lemma separate_message_fields (out frame:word 64) :
w2n out+96<=w2n heap_limit ->w2n heap_limit<=w2n frame ->w2n frame+280<=dimword 64 ->
forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt heap_limit);apply(f_equal w2n) in E.
cbn [List.In] in I;rewrite !frame_slot_offset in E by lia;lia.
Qed.
End Qz893.

Module Qz894.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz891 Qz893 Qz892 Qz4f.
Definition completed_frame_path {F} (s t:state 64 F) out ret body:=
exists entry mid frame,reached route_site s body entry /\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
forall scratch saved,w2n heap_limit<=w2n frame ->w2n frame+280<=dimword 64 ->
gas_cell mid frame 208=panSem.Word scratch ->gas_cell mid frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->output_marks t out scratch ret.
End Qz894.

Module Qz895.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz4fd Qz1c Qz9a.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import Qz891 Qz893 Qz892 Qz4f.
Import Qz894 Qz378 Qz62d Qz1e Qz602 Qz3de Qz23 Qz631 Qz630.
Import SourceSemantics Parameters.
Import alignment.
Import Qz3b5 Qz54 Qze1 Qz159 Qz5f9 Qz450 Qz378.
Import ffi.





Definition returned_packet {F}(t:state 64 F) out :=
exists sp fp,holds(saved_arena_packet out sp fp)(memory t) /\
(sp=n2w 0 \/ (w2n sp<=scratchEnd /\ aligned 3 sp /\safe_frame_mark sp fp)).
Definition returned_frame_marks {F}(mid:state 64 F) frame :=
w2n heap_limit<=w2n frame /\w2n frame+280<=dimword 64 /\
exists sp fp,gas_cell mid frame 208=panSem.Word sp /\gas_cell mid frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Lemma inner_exit_after_outer {F} root (s:state 64 F) p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro R;induction R;[reflexivity|eapply N.le_trans;[exact IHR|eapply child_exit_clock;eassumption]]. Qed.
End Qz895.

Module Qz896.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qz3b4 Qzef Qzde.
Import Qz3b5 Qz894.
Definition frame_open_body:=function_body guestFn_frame_open.
Example process_open_site:prefix_target(child_binding(strlit "frame_open"))[] process_body=
Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]process_child_tail).
Proof. reflexivity. Qed.
Example open_decl:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(frame_open_body,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP guest_table(strlit "process_message")=Some([(strlit "msg",One)],(process_body,One)).
Proof. vm_compute;reflexivity. Qed.
Definition child_suffix {F} root (start s t:state 64 F) tail ret:=
exists body_start last,reached root start tail body_start /\memory body_start=memory s /\
evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition frame_open_origin {F} root (start mid:state 64 F) frame:=
exists entry opened,reached root start frame_open_body entry /\
evaluate(frame_open_body,entry)=(Some(panSem.Return(ValWord frame)),opened) /\
child_suffix root start opened mid process_child_tail (ValWord frame).
Lemma process_open_origin {F} root (start s t:state 64 F) frame:
code start=guest_table ->reached root start process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
frame_open_origin root start t frame.
Proof.
intros C Site Run;destruct(message_child_origin root start s t _ _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ Site) C) Site process_open_site open_decl (proj2 child_return_checks) Run)
as (child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem created_open_origin {F} root (start s t:state 64 F) frame:
code start=guest_table ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->
exists mid,frame_open_origin root start mid frame /\child_suffix root start mid t creation_child_tail (ValWord frame).
Proof.
intros C Site Run;destruct(message_child_origin root start s t _ _ _ _ _ _ _ (eq_trans(reached_code _ _ _ _ Site) C) Site creation_child_site process_decl creation_returns_child Run)
as (child & entry & mid & b & z & Ret & Visit & Body & At & M & Q & T);injection Ret as <-.
exists mid;split;[exact(process_open_origin root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End Qz896.

Module Qz897.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz5c0 Qz3b3 Qz382 Qz67 Qz5f9 Qz4f Qz316.
Import alignment.

Import Qz5fa Qz3b4 Qzde Qz896 Qz1da Qz895 Qz54 Qz1 Qz3b5.
Definition opening_entry_observer (p:prog 64):=match p with
|Dec _ _ _ (DecCall k One f _ _) =>bool_decide(k=strlit "child") && bool_decide(f=strlit "frame_new")
|_=>false end.
Example opening_entry_excludes_writers:forallb(excluded_entry opening_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_entry_excludes_setup:forallb(excluded_entry opening_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem opening_entry_arenas {F}(start s:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_open_body s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Bound.
refine(paired_source_arena opening_entry_observer start s frame_open_body lower opening_entry_excludes_writers opening_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma opening_uses_clock {F}(s t:state 64 F) v:
evaluate(frame_open_body,s)=(Some(panSem.Return v),t) ->clock t<clock s.
Proof.
intro E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & z & _ & Bind & ->).
exact(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Bind).
Qed.
Theorem wrapper_frame_record {F}(start s t:state 64 F) body frame lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
(body=process_body \/body=creation_body) ->reached Qz1e.entry_call start body s ->
evaluate(body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
frame_record frame.
Proof.
intros M B U P Kind At Run Time.
assert(Origin:exists en opened,reached body s frame_open_body en /\
evaluate(frame_open_body,en)=(Some(panSem.Return(ValWord frame)),opened)).
{ destruct Kind as[->| ->].
- destruct(process_open_origin _ s s t frame (path_code _ _ (proj1 M) _ _ At) (reached_root _ _) Run)
as(en & opened & Reach & Call & _);exists en,opened;auto.
- destruct(created_open_origin _ s s t frame (path_code _ _ (proj1 M) _ _ At) (reached_root _ _) Run)
as(mid & (en & opened & Reach & Call & _) & _);exists en,opened;auto. }
destruct Origin as(en & opened & Reach & Call).
pose proof(inner_exit_after_outer _ _ _ _ Reach)as Bound;rewrite Run,Call in Bound;cbn [snd]in Bound.
pose proof(opening_uses_clock _ _ _ Call)as Strict.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(opening_entry_arenas start en (lower+1) M B U P Site ltac:(lia))
as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & End & _).
assert(Arena:frame_arena en)by(exists fp,sp;auto).
destruct(open_returns_record _ _ _ (path_code _ _ (proj1 M) _ _ Site) Arena Call)as(ptr & R & Record).
injection R as ->;exact Record.
Qed.
End Qz897.

Module Qz898.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz82 Qz55 Qz54 Qz64e Qz81 Qze1 Qz5 Qz3 Qz1e Qz378 Qz62d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition loop_control (p:prog 64):=match p with panLang.Break|panLang.Continue=>true|_=>false end.
Lemma loop_control_cell {F} root (s:state 64 F) a p:loop_control p=true ->normal_cell root s a p.
Proof.
destruct p;cbn [loop_control];try discriminate;intros _ u t r At Call _;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call;injection Call as <- <-;reflexivity.
Qed.
Section FrameChecker.
Variable writer:funname->bool.
Fixpoint returning_tree (depth:nat)(name:funname):bool:=
if writer name then true else match depth with
|O=>false
|S k=>match FLOOKUP guest_table name with
|Some(_,(body,_))=>effect_body loop_control(fun _ _=>false)(returning_tree k) body
|None=>false end end.
Lemma returning_tree_sound {F} root (s:state 64 F) a:
code s=guest_table ->returning_cell_calls root s a writer ->
forall depth,returning_cell_calls root s a (returning_tree depth).
Proof.
intros C Frontier depth;induction depth as[|d IH];intros f vs body ls rt Allowed Lookup u t ret At Call;
cbn [returning_tree]in Allowed;destruct(writer f)eqn:W.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- discriminate Allowed.
- exact(Frontier _ _ _ _ _ W Lookup _ _ _ At Call).
- destruct(FLOOKUP guest_table f)as[[params [p sh]]|]eqn:Decl in Allowed;[|discriminate Allowed].
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(checked_normal_effect_body root s a C loop_control (fun _ _=>false)(returning_tree d)
IH (loop_control_cell root s a) ltac:(intros;discriminate) p Allowed u t _ At Call I).
Qed.
End FrameChecker.
Import Qz629 Qz16f.
End Qz898.

Module Qz899.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Definition captured_frame_packet {F}(s:state 64 F) frame :=
exists sp fp,gas_cell s frame 208=panSem.Word sp /\gas_cell s frame 224=panSem.Word fp /\
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Local Opaque guestAst.
End Qz899.

Module Qz89a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import Qz32b.
Import Qz3b8 Qz42.
Import Qz4f9 Qz3b5 Qz3ba.
Fixpoint route_keeps_local key ds (p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::rest,Seq a _=>framed key a &&route_keeps_local key rest a
|seq_second::rest,Seq a b=>framed key a &&route_keeps_local key rest b
|conditional_yes::rest,If _ a _=>route_keeps_local key rest a
|conditional_no::rest,If _ _ b=>route_keeps_local key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&route_keeps_local key rest b
|_,_=>false end.
Theorem routed_local {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
route_keeps_local key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;try apply andb_true_iff in Frame as(Safe & Next).
all:rewrite(IH _ _ Tail ltac:(eassumption) Cu Steps).
1,2:inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
1,2:inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
Example msg_routes_keep_pointer:route_keeps_local(strlit "msg")to_ordinary route_body=true /\
route_keeps_local(strlit "msg")to_create route_body=true /\route_keeps_local(strlit "msg")to_child creation_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz89a.

Module Qz89b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.

Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz31b Qz771 Qz772 Qzf6 Qz773 Qz774 Qz4a8.
Local Opaque guest_table guestAst evaluate route_body creation_body create_route.
Import Qz89a Qz776 Qz4a2.
Lemma timed_wrapper_pointer {F} ds mark body goal (start last:state 64 F) msg:
unique_route ds mark body goal ->route_keeps_local(strlit "msg")ds body=true ->code start=guest_table ->
reached Qz1e.entry_call start goal last ->has_word last(strlit "msg")msg ->
exists en,clock last<=clock en /\ reached Qz1e.entry_call start body en /\has_word en(strlit "msg")msg.
Proof.
intros U K C At Msg;destruct(recover_route _ _ _ _ _ _ U C At) as(en & R & Steps).
exists en;split;[exact(lexical_clock _ _ _ _ _ Steps)|split;[exact R|]].
unfold has_word in *;rewrite <-(routed_local _ _ _ _ _ en last U K (path_code _ _ C _ _ R) Steps);exact Msg.
Qed.
Theorem routed_message_extent {F}(start s:state 64 F) ptr lower:mapped start ->earlier_constructors start lower ->
lower<=clock s ->reached Qz1e.entry_call start route_body s ->has_word s(strlit "msg")ptr ->w2n ptr+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(timed_message_operand _ _ _ _ _ _ _ _ route_callers (proj1 Map) Site Msg) as(p & u & Time & Calls & At & Arg & Same).
destruct Calls as[<-|[<-|[]]].
- assert(Env:forall x,reached Qz1e.entry_call start system_constructor x ->clock u<=clock x ->mapped x /\guest_arenas x).
{ intros x Rx Earlier;split;[split;[exact(path_code _ _ (proj1 Map) _ _ Rx)|rewrite(reached_domain _ _ _ _ Rx);exact(proj2 Map)]|exact(Constructors _ x (or_introl eq_refl) Rx ltac:(lia))]. }
destruct(proj1(local_system_message_funded start u ptr (proj1 Map) At Arg Env)) as(hp & fp & sp & _ & Ord & End & _);unfold ordered_arenas in Ord;lia.
- destruct(local_transaction_region_at_call start u ptr Map ltac:(intros x Rx Earlier;exact(Constructors _ x (or_intror eq_refl) Rx ltac:(lia))) At Arg)
as(hp & fp & sp & _ & Ord & End);unfold ordered_arenas in Ord;lia.
Qed.
Theorem process_message_extent {F}(start s:state 64 F) msg lower:mapped start ->earlier_constructors start lower ->
lower<=clock s ->reached Qz1e.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart.
Proof.
intros Map Constructors Low Site Msg.
destruct(timed_message_operand _ _ _ _ _ _ _ _ process_callers (proj1 Map) Site Msg) as(p & u & Time & Calls & At & Arg & Same).
destruct msg_routes_keep_pointer as(Ord & Cre & Child);destruct Calls as[<-|[<-|[]]].
- destruct(timed_wrapper_pointer _ _ _ _ start u msg child_route_checked Child (proj1 Map) At Arg) as(en & Before & Entry & Ptr).
destruct(timed_message_operand _ _ _ _ _ _ _ _ creation_callers (proj1 Map) Entry Ptr) as(q & z & Early & [<-|[]] & Visit & Z & _).
destruct(timed_wrapper_pointer _ _ _ _ start z msg create_route_checked Cre (proj1 Map) Visit Z) as(rt & Earlier & Rt & Word).
exact(routed_message_extent start rt msg lower Map Constructors ltac:(lia) Rt Word).
- destruct(timed_wrapper_pointer _ _ _ _ start u msg ordinary_route_checked Ord (proj1 Map) At Arg) as(rt & Earlier & Rt & Word).
exact(routed_message_extent start rt msg lower Map Constructors ltac:(lia) Rt Word).
Qed.
End Qz89b.

Module Qz89c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Definition rollback_function_quote n:=8+truncate_cost(N.of_nat n).
Theorem replayed_rollback_function {F}(s t:state 64 F)tab saved depth r k n:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
check_rollback_run n depth(memory s)tab saved=true ->
evaluate(function_body guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->k<=rollback_function_quote n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride") One(table_arg 8)(Seq truncate_loop(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t)) in Run.
assert(A:forall v,eval s(table_arg 8)=Some v ->forall u o h,
evaluate(Seq truncate_loop(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride") v s)=(o,u) -> o<>Some TimeOut ->
source_work statement_steps (Seq truncate_loop(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->
h<=1+truncate_cost(N.of_nat n)+(1+operand_steps (panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply fine_then_return;intros exit last j;apply(replayed_truncate_cost (set_var(strlit "stride")v s)last tab saved n depth exit j M);
[apply bind_other;[discriminate|exact T]|apply bind_other;[discriminate|exact N]|exact Calc]. }
pose proof(fine_decl_at _ _ _ _ s t r k _ A Run Done Work) as Bound.
change(k<=5+(1+truncate_cost(N.of_nat n)+2)) in Bound;unfold rollback_function_quote;lia.
Qed.
Theorem computed_rollback_function {F}(s t:state 64 F)tab saved fuel depth r k n:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
rollback_pass_bound fuel depth(memory s)tab saved=Some n ->
evaluate(function_body guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->k<=rollback_function_quote n.
Proof. intros M T N Calc;apply(replayed_rollback_function s t tab saved depth r k n M T N).
exact(pass_bound_checked _ _ _ _ _ _ _ Calc (Nat.le_refl _)). Qed.
End Qz89c.

Module Qz89d.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.
Definition frame_inputs {F}(s:state 64 F) depth ev rec tail:=
active_pointer s(strlit "ev")=Some ev /\active_pointer s(strlit "cur_cont")=Some rec /\
read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma current_inputs {F}(s:state 64 F) ev rec tail:
current_chain s ev rec tail ->exists d,frame_inputs s d ev rec tail.
Proof.
intros(E & R & Chain);exists(length((ev,rec)::tail));unfold frame_inputs,active_pointer;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(read_frames_complete _ _ _ _ Chain _ (Nat.le_refl _)).
Qed.




Definition gas_drop_check {F} depth(s:state 64 F)n:=match reflected_potential depth s with Some m=>m<?n|None=>false end.
End Qz89d.

Module Qz89e.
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
Import Qz394 Qz38b Qz55.
Import Qz396 Qz397.
Import Qz398 Qz3a7 Qz1c5.
Import Qz6d9 Qze1 Qz6dd Qz6db Qze0.
Import Qz6de.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=
match p with
|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end
|Seq first tail=>match evaluate(first,s) with (None,u)=>finish_prefix_payload tail u|_=>None end
|DecCall _ _ _ _ _=>FLOOKUP(locals s)payload_key
|_=>None end.
End Qz89e.

Module Qz89f.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Definition unwind_floor:=sourceBase-8.
Definition unwind_slots_left (address:N):=1+(heapEnd+39-N.max unwind_floor address)/40.
Definition unwind_pass_limit:=Eval vm_compute in unwind_slots_left 0.
End Qz89f.

Module Qz8a0.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz41 Qz5c Qz51.
Import Qz10 Qz337 Qz5f0 Qz5ef Qz5f4 Qz5ee.
Import Qz850 Qz84e Qz120 Qz7da Qzcb Qz11.
Import Qz852 Qz89f.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Import Qz1e Qz723 Qz6d8 Qz2d6 Qz75a.
Import Qz76c.
Import Qz397.
Import Qz851 Qz5f5 Qz5f1 Qz2ac.
Definition transition_up:=4+(4+segment_price erase_unwind unwind_step_ticks)*unwind_pass_limit.
Definition transition_delete_price:=Eval vm_compute in (2+(2+(2+(1+(counted_down+(1+(transition_up+2))))))).
Local Opaque segment_price.
End Qz8a0.

Module Qz8a1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz76b Qz2d9.
Import Qz7f Qz6d8 Qz6d7.
Definition needs_node {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->
exists n,has_word s(strlit "node")n.
Lemma choice_needs_node {F}:@needs_node F insert_choice.
Proof.
intros s t E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(FLOOKUP(locals s)(strlit "node")) as [[[n]| |]|] eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma decl_needs_node {F} k sh e p:k<>strlit "node" ->@needs_node F p ->@needs_node F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(normal_decl _ _ _ _ _ _ E) as (val & z & _ & B & _).
destruct(P _ _ B) as (n & N);exists n;unfold has_word in *;cbn [set_var set_locals locals] in N;
rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma row_needs_node {F}:@needs_node F insert_row.
Proof.
repeat(apply decl_needs_node;[discriminate|]).
intros s t E;destruct(sequence_normal _ _ _ _ E) as (u & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as (v & Choice & Tail).
destruct(choice_needs_node u v Choice) as (n & N);exists n;unfold has_word in *.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(framed_sound (strlit "node") p eq_refl s u None Reset I) in N end;exact N.
Qed.
End Qz8a1.

Module Qz8a2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Qz64.
Definition binary_go {F}(s:state 64 F):=has_word s(strlit "go")(n2w 0) \/has_word s(strlit "go")(n2w 1).
Definition flag_write (p:prog 64):bool:=match p with
|Assign Local key (panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/ w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post flag_write [strlit "go"] insert_row=true.
Proof. vm_compute;reflexivity. Qed.
Lemma insert_flag_binary {F}(s t:state 64 F):binary_go s ->evaluate(insert_row,s)=(None,t) ->binary_go t.
Proof.
intros Old Run;refine(check_local_post_sound insert_row s [strlit "go"] binary_go _ flag_write _
insert_row insert_flag_writes s t (reached_root _ _) Run Old).
- intros a b S;unfold binary_go,has_word;rewrite(S _ (or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold flag_write in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];
destruct(assignment_state _ _ _ _ E) as(v & [= <-] & ->);
unfold binary_go,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz8a2.

Module Qz8a3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz41 Qz369 Qz5f0.
Import Parameters.
Lemma insertion_choice_domain {F}(s t:state 64 F) node:
mapped s ->has_word s(strlit "node")node ->evaluate(insert_choice,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in insert_choice in change(evaluate(p,s)=(None,t)) in E.
pose proof(branch_guard s _ node (n2w 0) N) as Guard;destruct(bool_decide(node=n2w 0)) eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(take_false _ _ _ _ Guard) in E;destruct(normal_decl _ _ _ _ _ _ E) as(val & fin & Read & _).
destruct(loaded_inside false (increment(strlit "node")(n2w 0)) s val (proj2 Map) Read) as(addr & A & R).
rewrite(increment_eval _ _ _ _ N),(proj1 WORD_ADD_0) in A;injection A as <-;lia.
Qed.
Lemma returning_insert_node {F}(s t:state 64 F)node:
mapped s ->has_word s(strlit "node")node ->evaluate(insert_row,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4 (destruct(normal_decl _ _ _ _ _ _ Run) as(?x & ?u & ?Read & Tail & _);clear Run;rename Tail into Run).
destruct(sequence_normal _ _ _ _ Run) as(v & Reset & Rest).
destruct(sequence_normal _ _ _ _ Rest) as(z & Choose & Last).
destruct(assigned_value _ _ _ _ Reset) as(zero & [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(insertion_choice_domain st z node);[exact Map| |exact Choose] end.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition insert_cache_limit:=heapEnd+24.
Lemma changed_insert_address {F}(s t:state 64 F) a:
mapped s ->cursor_or_empty s ->evaluate(insert_row,s)=(None,t) ->~inactive(strlit "go")t ->
memory t a<>memory s a ->w2n a<insert_cache_limit.
Proof.
intros Map Cur Run On Changed;destruct(insert_row_cache s t (proj1 Map) Cur Run) as[Off|(_ & node & slot & N & S & Foot)];[contradiction|].
pose proof(returning_insert_node s t node Map N Run) as Bound.
rewrite Foot in Changed;destruct(bool_decide(repaired_cache slot node a)) eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]] _];unfold insert_cache_limit,word_add;rewrite w2n_n2w;
change(heapEnd) with 33806089704 in *;change(dimword 64) with 18446744073709551616;
change(w2n(n2w 8:word 64)) with 8 || change(w2n(n2w 16:word 64)) with 16 || change(w2n(n2w 24:word 64)) with 24;
rewrite N.mod_small by lia;lia.
Qed.
End Qz8a3.

Module Qz8a4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.

Definition packed_cursor (slot node:word 64):N:=
if bool_decide(slot=n2w 0) then w2n node
else if bool_decide(node=n2w 0) then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma packed_cursor_limit slot node:packed_cursor slot node<3*dimword 64.
Proof. unfold packed_cursor;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma packed_cursor_inj m slot node slot' node':
(slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) ->
(slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->
packed_cursor slot node=packed_cursor slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold packed_cursor;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0)) eqn:S0;destruct(bool_decide(slot'=n2w 0)) eqn:S1;
destruct(bool_decide(node=n2w 0)) eqn:N0;destruct(bool_decide(node'=n2w 0)) eqn:N1;
repeat match goal with H:bool_decide ?P=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>let N:=fresh in assert(N:~P) by(intro K;pose proof(proj2(bool_decide_spec P) K);congruence);clear H end;
intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot') by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node) by auto;assert(B:m slot=panSem.Word node') by auto;congruence.
Qed.
Definition cursor_word {F}(s:state 64 F)k:word 64:=n2w(local_index s k).
Lemma cursor_word_ok {F}(s:state 64 F) k w:has_word s(strlit k)w ->cursor_word s k=w.
Proof. intro H;unfold cursor_word,local_index;rewrite(ordered_index_word w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition cursor_label {F}(s:state 64 F):=packed_cursor(cursor_word s "slot")(cursor_word s "node").
Definition cursor_registers:=map strlit ["level";"result"].
Definition cursor_radix:=3*dimword 64.
Definition insertion_label {F}(s:state 64 F):=cursor_label s+cursor_radix*encode_slots cursor_registers s.
Definition insertion_labels:=cursor_radix*bank_size cursor_registers.
Lemma insertion_label_bound {F}(s:state 64 F):insertion_label s<insertion_labels.
Proof.
unfold insertion_label,insertion_labels,cursor_radix,cursor_label;pose proof(packed_cursor_limit (cursor_word s "slot")(cursor_word s "node")).
pose proof(slot_bank_bound cursor_registers s);change(dimword 64) with 18446744073709551616 in *;lia.
Qed.
Lemma cursor_contents {F}(s:state 64 F):cursor_or_empty s ->
let p:=cursor_word s "slot" in let n:=cursor_word s "node" in
p<>n2w 0 -> n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros [(p & n & P & N & H)|N];cbv zeta;rewrite(cursor_word_ok _ _ _ N).
- rewrite(cursor_word_ok _ _ _ P);auto.
- contradiction.
Qed.

Lemma insertion_label_recovers {F}(s u:state 64 F):
cursor_or_empty s ->cursor_or_empty u ->memory s=memory u ->
insertion_label s=insertion_label u ->
encode_slots(map strlit ["node";"slot";"level";"result"])s=
encode_slots(map strlit ["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold insertion_label in Eq.
pose proof(packed_cursor_limit (cursor_word s "slot")(cursor_word s "node")) as L.
pose proof(packed_cursor_limit (cursor_word u "slot")(cursor_word u "node")) as R.
fold(cursor_label s) in L;fold(cursor_label u) in R;unfold cursor_radix in Eq.
change(dimword 64) with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots cursor_registers s=encode_slots cursor_registers u) by lia.
assert(Label:cursor_label s=cursor_label u) by lia.
pose proof(cursor_contents s S) as Cs;pose proof(cursor_contents u U) as Cu;rewrite <-Mem in Cu.
destruct(packed_cursor_inj _ _ _ _ _ Cs Cu Label) as[Slot Node].
unfold cursor_word in Slot,Node;apply(f_equal w2n) in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall (st:state 64 F) key,local_index st key<dimword 64).
{ intros st key;unfold local_index,ordered_index;destruct(FLOOKUP(locals st)(strlit key)) as [[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(local_index s "node"+dimword 64*(local_index s "slot"+dimword 64*encode_slots cursor_registers s)=
local_index u "node"+dimword 64*(local_index u "slot"+dimword 64*encode_slots cursor_registers u)).
rewrite Slot,Node,Reg;reflexivity.
Qed.
End Qz8a4.

Module Qz8a5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz76b Qz8a2 Qz8a3 Qz8a4.
Definition insertion_registers:=map strlit ["node";"slot";"level";"result"].
Lemma encode_slots_app {F}(s:state 64 F) xs ys:
encode_slots (xs++ys) s=encode_slots xs s+bank_size xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn [List.app encode_slots];rewrite IH.
unfold bank_size;cbn [List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition running_insert {F}(entry s:state 64 F):=fallback_state entry s /\has_word s(strlit "go")(n2w 1).
Lemma reconstruct_running_insert {F}(entry s u:state 64 F):
running_insert entry s ->running_insert entry u ->
encode_slots insertion_registers s=encode_slots insertion_registers u ->
insertion_environment s=insertion_environment u ->set_clock(clock s)u=s.
Proof.
intros [S Go] [U Go'] Index Env;apply(reconstruct_insert_state entry s u S U);[|exact Env].
change(encode_slots(insertion_registers++[strlit "go"])s=encode_slots(insertion_registers++[strlit "go"])u).
rewrite !encode_slots_app,Index;cbn [encode_slots];rewrite(ordered_index_word w2n _ _ _ Go),(ordered_index_word w2n _ _ _ Go');reflexivity.
Qed.
Definition running_insert_iterations:=1+(1+insert_cache_limit)*insertion_labels.
Definition running_insert_loop:=4+(4+segment_price insert_row insert_step_ticks)*running_insert_iterations.
Local Opaque insert_cache_limit occupied_prefix occupied_heap bank_size encode_slots insert_row segment_price.
Theorem running_insert_descent {F} (s:state 64 F):
mapped s ->cursor_or_empty s ->words_in changing_slots s ->has_word s(strlit "go")(n2w 1) ->
Qzcb.work_at s (While descent_guard insert_row) running_insert_loop.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:running_insert s s) by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(phased_while_fine statement_steps descent_guard insert_row (running_insert s)
(fun st=>occupied_prefix (N.to_nat insert_cache_limit)(memory st)) insertion_label insertion_environment
insertion_labels (segment_price insert_row insert_step_ticks) insert_fine_row
(fun st H=>proj1(proj1 H)) (fun st _=>insertion_label_bound st)
(fun a b Sa Sb Lab Env=>reconstruct_running_insert s a b Sa Sb
(insertion_label_recovers a b (proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env) Lab) Env)) as Bound.
assert(Step:forall st res u,running_insert s st ->0<clock st ->
evaluate(insert_row,dec_clock st)=(res,u) ->repeats_loop res=true ->
(running_insert s u /\occupied_prefix (N.to_nat insert_cache_limit)(memory u)<=occupied_prefix (N.to_nat insert_cache_limit)(memory st) /\
(occupied_prefix (N.to_nat insert_cache_limit)(memory u)=occupied_prefix (N.to_nat insert_cache_limit)(memory st) ->insertion_environment u=insertion_environment st)) \/
enters_loop descent_guard u=false).
{ intros st res u [(Map & Link & Slots & Frame) Flag] _ E Repeats.
destruct res as [o|];[destruct o;try discriminate Repeats;exfalso;exact(row_no_continue _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u)) as [Off|Live].
- right;unfold enters_loop;cbn [descent_guard run_guard eval];unfold inactive,has_word in Off;rewrite Off;reflexivity.
- left;destruct(continuing_row_heap st u (proj1 Map) Link E Live) as [Next Clear].
split.
+ split;[|destruct(insert_flag_binary (dec_clock st) u (or_intror Flag) E) as[Z|One];[contradiction|exact One]].
split;[exact(mapped_preserved _ _ _ _ E Map)|split;[exact Next|split;[exact(row_keeps_scalar_slots changing_slots (dec_clock st) u Slots E)|]]].
intros key Out;rewrite(row_outside_slots _ _ E key Out);exact(Frame key Out).
+ split;[exact(prefix_mono _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a)) as [Eq|Diff];[exact Eq|].
pose proof(changed_insert_address (dec_clock st) u a Map Link E Live Diff) as Inside.
pose proof(prefix_drop (N.to_nat insert_cache_limit) (memory st) (memory u) Clear (N.to_nat(w2n a))
(nat_projection_lt _ _ Inside) ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(row_quiet_or_off (dec_clock st) u (proj1 Map) E) as [Stop|Unchanged];[contradiction|].
unfold insertion_environment;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold running_insert_loop,running_insert_iterations.
change(statement_steps(While descent_guard insert_row)) with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap (N.to_nat insert_cache_limit)(memory s)) as Cap;rewrite N2Nat.id in Cap;exact Cap.
Qed.
End Qz8a5.

Module Qz8a6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import Qz11c Qz50 Qz51 Qz1c Qz2ce Qz2cd Qz8f Qz42 Qz65.
Import asm.
Import Qz2d1 Qz75b.
Local Opaque evaluate.
Import Qz75c Qz75d Qz89 Qz55 Qz2cb Qz40 Qz88.
Import Qz75e Qz75f Qz5ec Qz94.
Import Qz760 Qz761.
Import Qz764 Qz763 Qz766 Qz765 Qz768 Qz767 Qz762 Qz76a Qz54 Qzb3 Qz207 Qz7c Qz10 Qzf.
Import FunctionalExtensionality.
Import Qz76b Qz2d9.
Import Qz8a1 Qz8a5 Qz76c Qz6d7 Qz6d8 Qz1e.
Definition running_entry_price:=declaration_work insertion_prologue
(1+running_insert_loop+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque running_insert_loop.
Theorem running_entry_work {F} (s:state 64 F) node level:
mapped s ->has_word s(strlit "node") node ->has_word s(strlit "level")level ->
Qzcb.work_at s (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply declaration_work_sound.
cbn [insertion_prologue insert_decl insertion_tail after_declarations];intros x [= <-] y [= <-] z [= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:words_in changing_slots entry).
{ intros key K;cbn [changing_slots List.map List.In] in K;destruct K as [<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first [exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:cursor_or_empty entry).
{ left;exists(n2w 0),node;unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(fine_then_return (While descent_guard insert_row) _ entry t r k _ _ E NT W).
apply(running_insert_descent entry M Link Scalars);unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz7f.
Lemma invalid_node_budget {F} (s:state 64 F) iterations:1<=iterations ->
mapped s ->(~exists n,has_word s(strlit "node")n) ->
Qzcb.work_at s (While descent_guard insert_row) (4+(4+segment_price insert_row insert_step_ticks)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=segment_price insert_row insert_step_ticks).
assert(B:k<=statement_steps(While descent_guard insert_row)+(statement_steps(While descent_guard insert_row)+price)*1).
{ eapply(ranked_fine_work statement_steps descent_guard insert_row (fun st j=>st=s /\j=1) price);
[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u [-> ->] G NZ Pos B Ok;split;[intros h H;exact(insert_fine_row (dec_clock s) _ _ _ M B Ok H)|].
destruct res as [o|];[destruct o|];try reflexivity;exfalso;first[exact(row_no_continue _ _ B)|exact(Bad(row_needs_node (dec_clock s) u B))]. }
change(statement_steps(While descent_guard insert_row)) with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent running_insert_loop.
Lemma running_from_level {F} (s:state 64 F) level:
mapped s ->has_word s(strlit "level")level ->
Qzcb.work_at s (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros M L;destruct(classical_dec(exists node,has_word s(strlit "node")node)) as [[n N]|Bad].
- exact(running_entry_work s n level M N L).
- rewrite insertion_prologue_checked;apply declaration_work_sound.
cbn [insertion_prologue insert_decl insertion_tail after_declarations];intros x [= <-] y [= <-] z [= <-].
intros r t k E NT W;eapply fine_then_return;[|exact E|exact NT|exact W].
apply(invalid_node_budget _ running_insert_iterations);[unfold running_insert_iterations;lia|exact M|];intros (n & N);apply Bad;exists n.
unfold has_word in *;cbn [set_var set_locals locals] in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem installed_running_insert {F} (start:state 64 F):code start=guest_table ->
reached_budget Qz1e.entry_call start (function_body guestFn__mpt_insert_node) running_entry_price.
Proof.
intros C s r t k Site M;destruct(reached_short_insertion start s C Site) as (n & K & Zero & Bound).
exact(running_from_level s (n2w 0) M Zero r t k).
Qed.
End Qz8a6.

Module Qz8a7.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz41 Qz5c Qz51.
Import Qz10 Qz337 Qz5f0 Qz5ef Qz5f4 Qz5ee.
Import Qz850 Qz84e Qz120 Qz7da Qzcb Qz11.
Import Qz852 Qz89f.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Import Qz1e Qz723 Qz6d8 Qz2d6 Qz75a.
Import Qz76c.
Import Qz397.
Import Qz851 Qz5f5 Qz5f1 Qz2ac.
Import Qz8a0 Qz8a6.
Definition running_set_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",running_entry_price) |+ (strlit "_mpt_delete_node_body",transition_delete_price)).
Definition running_set_price:=Eval vm_compute in match normal_lookup running_set_table(strlit "mpt_set") with Some n=>n|None=>0 end.
Lemma running_set_checked:normal_lookup running_set_table(strlit "mpt_set")=Some running_set_price.
Proof. vm_compute;reflexivity. Qed.
End Qz8a7.

Module Qz8a8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.
Import Qz89d.
Import Qz394 Qz6df Qz6db Qz6dd Qz6da Qz3a7 Qz6de Qz6d9 Qz396 Qz85b Qz336 Qze1 Qz5f6.
Import Qz89e Qz89f Qz8a0.
Import Qz8a7.
Definition running_state_root_quote:=full_root_calc running_set_price unit_root_price from_witness_work.
Definition running_state_root:=Eval vm_compute in match running_state_root_quote with Some n=>n|None=>0 end.
Lemma running_state_root_checked:running_state_root_quote=Some running_state_root.
Proof. vm_compute;reflexivity. Qed.










Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz8a8.

Module Qz8a9.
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
Import Qz31b Qz17b.
Section Origin.
Context {F:Type}.
Variable tag:mlstring.
Variable err:panSem.v 64.
Let target:option(result 64):=Some(Exception tag err).

Theorem exception_origin (x:prog 64*state 64 F) :
forall t,evaluate x=(target,t) ->
exists label e u,reached (fst x)(snd x)(Raise label e)u /\ label=tag /\eval u e=Some err.
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);intros t Run;cbn [fst snd].
assert(Descend:forall q u z,child_run p s q u ->evaluate(q,u)=(target,z) ->
exists label e v,reached p s (Raise label e)v /\label=tag /\eval v e=Some err).
{ intros q u z Edge Body;destruct(IH(q,u)(child_decreases _ _ _ _ Edge) z Body) as (label & e & v & R & T & E).
exists label,e,v;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact R]|auto]. }
clear IH;destruct p.
all:try solve[rewrite evaluate_eqn in Run;discriminate Run].
all:rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[case_evals Run; repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end;discriminate Run].
- destruct(eval s e) as [v|] eqn:V;[|discriminate Run].
destruct(bool_decide _) eqn:Shape;[|discriminate Run].
destruct(evaluate(p,set_locals(locals s |+ (m,v))s)) as [r u] eqn:Body.
injection Run as -> _.
eapply (Descend p (set_var m v s));[apply dec_run;[exact V|now apply bool_decide_spec in Shape]|exact Body].
- destruct(OPT_MMAP _ _) as [vs|];[|discriminate Run].
destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0);try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0) as [[[x]| | ]|];try discriminate Run.
destruct(mem_store_32 _ _ _ _ _);discriminate Run.
- destruct(eval s e) as [[[w]| | ]|],(eval s e0) as [[[x]| | ]|];try discriminate Run.
destruct(mem_store_byte _ _ _ _ _);discriminate Run.
- destruct(evaluate(p1,s)) as[[r|]u] eqn:First.
+ injection Run as -> _;eapply Descend;[apply seq_left_run|exact First].
+ eapply Descend;[exact(seq_right_run _ _ _ _ First)|exact Run].
- destruct(eval s e) as [[[w]| | ]|] eqn:Cond;try discriminate Run.
pose proof(branch_run e p1 p2 s w Cond) as Edge.
destruct(negb _);[eapply Descend;[exact Edge|exact Run]|eapply Descend;[exact Edge|exact Run]].
- destruct(eval s e) as [[[w]| | ]|] eqn:Cond;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0))) eqn:On;[|discriminate Run].
assert(Nonzero:w<>n2w 0) by(intro Z;subst;discriminate On).
destruct(clock s=?0) eqn:Clock in Run;[discriminate Run|apply N.eqb_neq in Clock].
rewrite ?fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
+ eapply (Descend (While e p) u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
+ apply(Descend p (dec_clock s) u).
* exact(while_body_run e p s w Cond Nonzero Clock).
* assert(Result:target=Some(Exception m v)) by exact(eq_sym(f_equal fst Run)).
rewrite Result;exact Body.
+ eapply (Descend (While e p) u t);[eapply while_next_run;[exact Cond|exact Nonzero|exact Clock|exact Body|auto]|exact Run].
- destruct o as [[dst handler]|].
all:destruct(extra.OPT_MMAP _ _) as[vs|] eqn:Args;[|discriminate Run].
all:destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate Run].
all:destruct(clock s=?0) eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
all:rewrite ?fix_clock_evaluate in Run.
all:assert(Entry:entry_call s m l b ls rt) by(exists vs;auto).
all:destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
all:try solve[destruct(negb _) in Run;[discriminate Run|destruct dst as [[kind key]|];try discriminate Run;destruct(is_valid_value _ _ _ _) in Run;discriminate Run]].
all:try solve[destruct(negb _) in Run;discriminate Run].
+ destruct handler as [[catch [key h]]|].
* destruct(bool_decide _) eqn:Tag in Run.
-- apply bool_decide_spec in Tag;subst.
destruct(FLOOKUP(eshapes s)catch) as[shape|] eqn:Sh;[|discriminate Run].
destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as[Shape Valid];apply bool_decide_spec in Shape.
eapply Descend;[eapply handler_run;eassumption|exact Run].
-- eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
* eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
+ eapply Descend;[eapply called_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
- destruct(extra.OPT_MMAP _ _) as[vs|] eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate Run].
destruct(clock s=?0) eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock];rewrite ?fix_clock_evaluate in Run.
assert(Entry:entry_call s m0 l b ls rt) by(exists vs;auto).
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]u] eqn:Body;[destruct r|];try discriminate Run.
+ destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,set_var m v(set_locals(locals s)u))) as [r last] eqn:Tail.
injection Run as -> _.
eapply Descend;[eapply continuation_run;eassumption|exact Tail].
+ eapply Descend;[eapply bound_run;exact Entry|let R:=fresh "Result" in pose proof(eq_sym(f_equal fst Run)) as R;cbn [fst] in R;rewrite R;exact Body].
- case_evals Run;repeat match type of Run with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- destruct(FLOOKUP _ _) as [shape|];[|discriminate Run].
destruct(eval s e) as [v|] eqn:V;[|discriminate Run].
destruct(_ && _)%bool;[|discriminate Run].
injection Run as -> -> _;exists tag,e,s;repeat split;apply reached_root || exact V.
- case_evals Run;destruct(lookup_kvar _ _ _) as [[[previous]| | ]|];try discriminate Run.
unfold sh_mem_load in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
- case_evals Run;unfold sh_mem_store in Run;repeat match type of Run with context[if ?b then _ else _]=>destruct b;try discriminate Run end.
all:destruct(ffi.call_FFI _ _ _ _);discriminate Run.
Qed.
End Origin.
End Qz8a9.

Module Qz8aa.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz81 Qz32b Qz36d Qz2ea Qz1da Qz316 Qz330 Qz32a Qz31f.

Definition child_release_mark p:=
match preceding_pair p with Some child_pair=>true|_=>false end.
Definition child_revert_branch:=match prep_handler with
|Seq (If _ yes _) _=>yes
|_=>Skip
end.
Definition child_revert_if:=match prep_handler with Seq test _=>test|_=>Skip end.
Definition child_branch_mark:=immediate_mark child_release_mark.
Definition child_if_mark:=immediate_mark child_branch_mark.
Definition child_handler_mark:=immediate_mark child_if_mark.
Definition child_catch_mark:=immediate_mark child_handler_mark.
Definition child_error_mark:=immediate_mark child_catch_mark.
Definition child_reservoir_mark:=immediate_mark child_error_mark.
Definition child_arm_mark:=immediate_mark child_reservoir_mark.
Definition child_preparation_mark:=immediate_mark child_arm_mark.

Example checked_child_restore_parents:
sole_parent child_release_mark child_revert_branch /\
sole_parent child_branch_mark child_revert_if /\
sole_parent child_if_mark prep_handler /\
sole_parent child_handler_mark catch_prepare /\
sole_parent child_catch_mark error_binding /\
sole_parent child_error_mark reservoir_binding /\
sole_parent child_reservoir_mark snapshot_arm /\
sole_parent child_arm_mark preparation /\
sole_parent child_preparation_mark after_open_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz8aa.

Module Qz8ab.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz81 Qz32b Qz36d Qz2ea Qz1da Qz316 Qz330 Qz32a Qz31f.

Import panSem panProps.
Import Qz8aa Qz1e Qze1 Qz896 Qze0 Qz1.
Local Opaque root_open root_open_cont after_open_site preparation evaluate guest_table.

Import words.
Import finite_map.
Import asm.
Import Qz173.

Definition caught_revert_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)).
Example child_revert_shape:child_revert_if=If caught_revert_guard child_revert_branch panLang.Skip.
Proof. reflexivity. Qed.
Lemma revert_selected {F} (s t:state 64 F):
child_run child_revert_if s child_revert_branch t -> s=t /\ has_word s(strlit "perr")(n2w 1).
Proof.
rewrite child_revert_shape;intro Step;inversion Step;subst.
destruct(negb(bool_decide(w=n2w 0))) eqn:On in H4;[|discriminate H4].
split;[reflexivity|].

change((match FLOOKUP(locals t)(strlit "perr") with
|Some(Val(Word a))=>Some(ValWord(if bool_decide(a=n2w 1) then n2w 1 else n2w 0))
|_=>None end)=Some(ValWord w)) in H5.
destruct(FLOOKUP(locals t)(strlit "perr")) as [[[a]| | ]|] eqn:A;try discriminate H5.
destruct(bool_decide(a=n2w 1)) eqn:Same.
- apply bool_decide_spec in Same;subst a;exact A.
- injection H5 as <-;discriminate On.
Qed.
Theorem child_restore_requires_revert {F} (start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(scratch_restore child_pair)s ->
exists en failed,reached Qz1e.entry_call start depth_prepare en /\
evaluate(depth_prepare,en)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),failed).
Proof.
intros C Path;destruct checked_child_restore_parents as (A & B & D & E & _).
destruct(recover_sole_parent _ _ _ _ _ A C Path eq_refl) as (u1 & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ B C P1 eq_refl) as (u2 & P2 & X2).
destruct(recover_sole_parent _ _ _ _ _ D C P2 eq_refl) as (u3 & P3 & X3).
destruct(recover_sole_parent _ _ _ _ _ E C P3 eq_refl) as (u4 & P4 & X4).
destruct(revert_selected _ _ X2) as [_ Value].
assert(Local:locals u2=locals u3).
{ unfold child_revert_if,prep_handler in X3;inversion X3;subst;reflexivity. }
unfold has_word in Value;rewrite Local in Value.
assert(Decl:FLOOKUP guest_table(strlit "depth0_prepare")=Some([],(depth_prepare,One))) by(vm_compute;reflexivity).
unfold catch_prepare in X4;inversion X4;subst.
- match goal with Entry:Qz81.entry_call u4 _ _ _ _ _ |- _=>destruct Entry as (vs & Args & Look & _) end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P4) Decl Look) as Eq;discriminate Eq.
- cbn [set_var set_locals locals] in Value;rewrite FLOOKUP_UPDATE in Value;injection Value as ->.
match goal with Entry:Qz81.entry_call u4 _ _ _ _ _ |- _=>pose proof Entry as (vs & Args & Look & Time) end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ P4) Decl Look) as Eq;subst.
match goal with Run:evaluate(_,?en)=(Some(Exception _ _),?failed) |- _=>exists en,failed end.
split;[eapply reached_child;[exact P4|eapply called_run;eassumption]|assumption].
Qed.
End Qz8ab.

Module Qz8ac.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qze1 Qz81 Qz318 Qz36d Qz61c Qz8a9 Qz8ab Qz330 Qz316 Qz1e.

Theorem depth_preparation_no_revert {F} (s t:state 64 F) :
code s=guest_table ->
evaluate(depth_prepare,s)<>(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t).
Proof.
intros C Run.
destruct(exception_origin (strlit "EvmErr") (ValWord(n2w 1)) (depth_prepare,s) t Run)
as (label & e & u & At & -> & Value).
pose proof(excluded_reach may_raise_revert checked_preparation_members closed_preparation_members
depth_prepare s (Raise (strlit "EvmErr") e) u C preparation_revert_source_check At) as Excluded.
change((match e with Const w=>bool_decide(w=n2w 1)|_=>true end)=false) in Excluded.
destruct e;try discriminate Excluded.
cbn [eval] in Value;injection Value as ->;discriminate Excluded.
Qed.

Theorem child_restore_unreachable {F} (start s:state 64 F) :
code start=guest_table ->~reached Qz1e.entry_call start(scratch_restore child_pair)s.
Proof.
intros C Path;destruct(child_restore_requires_revert start s C Path) as (en & failed & At & Run).
exact(depth_preparation_no_revert en failed (path_code _ _ C _ _ At) Run).
Qed.
End Qz8ac.

Module Qz8ad.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.
Import Qz89d.
Import Qz394 Qz6df Qz6db Qz6dd Qz6da Qz3a7 Qz6de Qz6d9 Qz396 Qz85b Qz336 Qze1 Qz5f6.
Import Qz89e Qz89f Qz8a0.
Import Qz8a7.
Import Qz8a8 Qz5d8 Qz45b Qz458.
Import Qz5f7.
Import Qz8ac Qz6f8 Qz5d5 Qz330 Qz316.
Definition checked_live_saved_pairs {F} (start:state 64 F):=
forall tag s,tag<>child_pair ->
reached Qz1e.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz1e.entry_call start (clock s+1) ->
saved_pair_words Qz1e.entry_call start (clock s+1) ->
pair_words_check tag s=true.
Lemma live_saved_pairs_sound {F} (start:state 64 F):
panSem.code start=guest_table ->checked_live_saved_pairs start ->checked_saved_pairs start.
Proof.
intros C Live tag s At Prior Saved.
destruct tag.
- exact(Live system_pair s ltac:(discriminate) At Prior Saved).
- exact(Live transaction_pair s ltac:(discriminate) At Prior Saved).
- exact(Live continuation_pair s ltac:(discriminate) At Prior Saved).
- exfalso;exact(child_restore_unreachable start s C At).
Qed.
End Qz8ad.

Module Qz8ae.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz3b6 Qz775 Qz2ea Qz776 Qz4a6 Qz6f8 Qz8ad.
Definition observes_message_alloc p:=root_constructor_mark p || root_open_header p.
Example message_alloc_excludes_writers:forallb(excluded_entry observes_message_alloc arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_alloc_excludes_initializers:forallb(excluded_entry observes_message_alloc init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem paired_message_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->saved_pair_words Qz1e.entry_call s lower ->
observes_message_alloc p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena observes_message_alloc s u p lower message_alloc_excludes_writers message_alloc_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma paired_earlier_constructors {F}(start:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
earlier_constructors start lower.
Proof. intros M B U P p s H At Low;destruct H as[H|H];subst p;lazymatch type of At with reached _ _ ?q _=>exact(paired_message_arenas start s q lower M B U P eq_refl At Low) end. Qed.
End Qz8ae.

Module Qz8af.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz5d5 Qz330 Qz63 Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qzd4 Qz32b Qz3b5 Qz896 Qz1 Qz4a Qz1da Qzef Qz3b6 Qz3dc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzde Qz2c4.
Definition opened_child_layout {F}(t:state 64 F) child:=
frame_record child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
exists rec,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Theorem opened_root_layout input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start root_open x ->
Qz81.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]
frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->captured_frame_packet t child /\ opened_child_layout t child.
Proof.
intros D start U P Site Enter Run Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached Qz1e.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[msg ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists msg;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & msg & Arg & Msg).
destruct(timed_root_message start x msg C Site Arg)as(proc & Clock & At & Ptr & _).
assert(Ord:clock en<=clock x)by(unfold en;cbn [clock set_locals dec_clock set_clock];lia).
pose proof(process_message_extent start proc msg (lower+1) M (paired_earlier_constructors start (lower+1) M B U P)
ltac:(lia) At Ptr)as Extent.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(gas_cell en msg 120)as[len]eqn:L;destruct(gas_cell en msg 40)as[g]eqn:G;destruct(gas_cell en msg 48)as[bank]eqn:Bank.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Length.
destruct(frame_open_saves_arena_marks en t parent (n2w 0) msg fp sp len g bank _ Me Empty Ev Cur Kind Msg Fp Sp
Order (or_introl Gap) Room L Length G Bank Run)as(rec & E & Active & X & Y).
injection E as <-;split;[exists sp,fp;unfold safe_frame_mark;auto 7|].
assert(Arena0:frame_arena en)by(exists fp,sp;auto 7).
destruct(open_returns_record en t _ (proj1 Me) Arena0 Run)as(f & Eq & Record);injection Eq as <-.
destruct(frame_open_disjoint_memory en t parent (n2w 0) msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Length G Bank Run)as(f & _ & Eq & _ & _ & _ & _ & _ & Rec).
injection Eq as <-;split;[exact Record|split;assumption].
Qed.
End Qz8af.

Module Qz8b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz8af Qz899 Qz4a Qzde Qzd4 Qz378 Qz5 Qz3 Qz1da Qz36e Qz36d Qz17a Qz17b Qzc Qz10 Qz55 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition frame_mark_cells child sp fp:heap_assertion:=
separating_conjunction(word_points_to(child+n2w 208)%w (Word sp))
(word_points_to(child+n2w 224)%w (Word fp)).
Lemma frame_mark_cells_exact {F}(s:state 64 F) child sp fp: frame_record child ->
holds(frame_mark_cells child sp fp)(memory s) <->
gas_cell s child 208=Word sp /\ gas_cell s child 224=Word fp.
Proof.
intros(_ & Fit & _);change(w2n child+280<=2965299200)in Fit.
cbn[frame_mark_cells separating_conjunction word_points_to holds cells];split;[tauto|].
intros H;split;[|exact H];intros a -> Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz8b0.

Module Qz8b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qz4a Qzde Qzd4 Qz8b0 Qz899 Qz3c9 Qz149 Qz3d2 Qz8c Qz378 Qz2b5 Qz36e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition active_child {F}(s:state 64 F) child:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord child).
Lemma active_mark_separate child sp fp a i:
frame_record child ->cells(frame_mark_cells child sp fp)a ->i<=200 ->a<>(child+n2w i)%w.
Proof.
intros(_ & Fit & _) [->| ->] Small Eq;change(w2n child+280<=2965299200)in Fit;
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma active_frame_read {F}(s:state 64 F) child i:
mapped s ->frame_record child ->active_child s child ->i<280 ->i mod 8=0 ->
exists w,eval s(gas_load(strlit "ev")i)=Some(ValWord w).
Proof.
intros M Fr Ev Bound Al;destruct(gas_cell s child i)as[w]eqn:V;exists w.
exact(frame_slot_read s child i w Ev (scalar_frame_access s child i M Fr Bound Al) V).
Qed.
Theorem refill_child_marks {F}(s t:state 64 F) child ret:
mapped s ->frame_record child ->active_child s child ->captured_frame_packet s child ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
active_child t child /\captured_frame_packet t child.
Proof.
intros M Fr Ev (sp & fp & X & Y & Bound & Al & Safe) Run.
destruct(active_frame_read s child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read s child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ Check s t _ (proj1 M) Run);exact Ev|].
assert(H:holds(frame_mark_cells child sp fp)(memory t)).
{ apply(holds_local _ (memory s) (memory t));[|apply(proj2(frame_mark_cells_exact s child sp fp Fr));auto].
intros a In;apply(refill_frame_writes s t child left spill ret Ev L S Run).
intros i I;apply(active_mark_separate child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(frame_mark_cells_exact t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
Theorem halt_child_marks {F}(s t:state 64 F) child err ret:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->captured_frame_packet s child ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->captured_frame_packet t child.
Proof.
intros M Fr Ev Err (sp & fp & X & Y & Bound & Al & Safe) Run.
destruct(active_frame_read s child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read s child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
assert(H:holds(frame_mark_cells child sp fp)(memory t)).
{ apply(holds_local _ (memory s) (memory t));[|apply(proj2(frame_mark_cells_exact s child sp fp Fr));auto].
intros a In;apply(halt_frame_writes s t child spent left err ret Ev Err S L Run).
intros i I;apply(active_mark_separate child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(frame_mark_cells_exact t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
End Qz8b1.

Module Qz8b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz8c Qz50 Qz51 Qz40 Qz64 Qz4d Qz73 Qz1c5 Qz9e Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz67 Qz8f Qzf7 Qze7.
Import Qz381 Qz2e0.
Import Qzdf Qz3af Qz380 Qz42.
Import Qz3b0 Qz173 Qz55 Qz56.
Import Qz382 Qz3b1 Qz320 Qze3 Qze0 Qz18 Qz1da Qz81 Qzc3.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz3b2 Qz2c2 Qzf0.
Import Qzef Qzde.
Import Qz3b5 Qz896 Qz5fa Qz895 Qze1 Qz8af Qz899 Qze3 Qz23 Qz5d5 Qz330 Qz1da Qz2ea Qz2e0 Qz3b4 Qz54.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Lemma returning_child_path {F}(s t:state 64 F) p name args ps callee tail child:
code s=guest_table ->
prefix_target(child_binding name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP guest_table name=Some(ps,(callee,One)) ->checked_return 12(strlit "child")tail=true ->
evaluate(p,s)=(Some(panSem.Return(ValWord child)),t) ->
exists caller ls rt opened after last,
reached p s (DecCall(strlit "child")One name args tail)caller /\
Qz81.entry_call caller name args callee ls rt /\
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
reached Qz1e.entry_call start tail s ->has_word s(strlit "child")frame ->
captured_frame_packet s frame ->evaluate(tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->captured_frame_packet t frame.
Lemma captured_packet_memory {F}(s t:state 64 F) frame:
memory t=memory s ->captured_frame_packet s frame ->captured_frame_packet t frame.
Proof. intros M (sp & fp & X & Y & Bound & A & O);exists sp,fp;unfold gas_cell in *;rewrite M;auto. Qed.
Definition opened_tail_preserves_marks {F}(start:state 64 F)lower:=
forall s t frame,reached Qz1e.entry_call start process_child_tail s ->has_word s(strlit "child")frame ->
opened_child_layout s frame ->captured_frame_packet s frame ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord frame)),t) ->
lower<=clock t ->captured_frame_packet t frame.
Theorem opened_process_returns_marks input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
opened_tail_preserves_marks start lower ->
forall s t frame,reached Qz1e.entry_call start process_body s ->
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
End Qz8b2.

Module Qz8b3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz17c.
Import Qz3e3 Qz3dc.
Example closed_active_frame:forallb(entry_ok(strlit "ev")leaves_frame_ptr)(functions guestAst)=true /\forallb(entry_ok(strlit "cur_cont")leaves_frame_ptr)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example prologue_keeps_active:keeps_key(strlit "ev")leaves_frame_ptr prologue=true /\keeps_key(strlit "cur_cont")leaves_frame_ptr prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_active_globals {F}(s t:state 64 F) r:code s=guest_table -> evaluate(prologue,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(run_keeps_key _ _ (proj1 closed_active_frame)(prologue,s) C (proj1 prologue_keeps_active) r t E)|exact(run_keeps_key _ _ (proj2 closed_active_frame)(prologue,s) C (proj2 prologue_keeps_active) r t E)].
Qed.
End Qz8b3.

Module Qz8b4.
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
Import Qz60e Qz611 Qz4e8.
Import Qz8b3 Qz60c Qz477 Qz4f5 Qz56 Qz703.




Definition active_cell {F}(s:state 64 F) ev rec a (w:word_lab 64):=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\memory s a=w.
Lemma active_cell_frame {F}(s t:state 64 F) ev rec a w:memory_globals t=memory_globals s ->active_cell s ev rec a w ->active_cell t ev rec a w.
Proof. intro Eq;unfold active_cell;rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);auto. Qed.
Lemma mapped_handler_cell {F}(s t:state 64 F) ev rec err ret a w:
mapped s ->empty_word s ->active_cell s ev rec a w ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
handler_outside ev rec a ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->active_cell t ev rec a w.
Proof.
intros M [empty Empty] (Ev & Rec & Tag) Sep (Room & Access) Outside Err Run.
pose proof(proj1 M) as C.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
split;[exact Et|split;[exact Ct|rewrite Safe;assumption]].
Qed.
End Qz8b4.

Module Qz8b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition mark_offsets (a child:word 64):=a=(child+n2w 208)%w \/a=(child+n2w 224)%w.
End Qz8b5.

Module Qz8b6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Definition mark_safe_slots:list N:=[0;64;104;184].
Definition mark_slot_helpers:=List.map strlit ["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:
forallb(slot_routine(member_name mark_slot_helpers)mark_safe_slots)mark_slot_helpers=true /\
forallb(preserves_key(strlit "ev")5)mark_slot_helpers=true.
Proof. vm_compute;auto. Qed.
Definition slot_dispatch_check op:=
match dispatch_route op dispatcher with
|Some(_,Some p)=>frame_writes(member_name mark_slot_helpers)mark_safe_slots p && checked_writes p
|_=>false end.


Local Opaque dispatcher evaluate guest_table.



Import Qz8b2 Qz1b0.
End Qz8b6.

Module Qz8b7.
Import Base.
Import words.
Import lemmas.
Import Qz4a.
Open Scope N_scope.

Inductive builder_region :=
| BuilderArena (base:word 64)
| BuilderKeyBuffer (buf:word 64).

Coercion BuilderArena : word >-> builder_region.

Definition builder_base region:=match region with BuilderArena base|BuilderKeyBuffer base=>base end.
Definition builder_end region (tx:word 64):=match region with
|BuilderArena _=>tx|BuilderKeyBuffer buf=>(buf+n2w 64)%w end.
Definition builder_buffer_binding region (buf:word 64):=match region with
|BuilderArena base=>w2n base<=w2n buf|BuilderKeyBuffer key=>key=buf end.
Lemma bound_key_region region tx buf:
builder_buffer_binding region buf ->w2n buf+64<=w2n tx ->
w2n(builder_base region)<=w2n buf /\w2n buf+64<=w2n(builder_end region tx).
Proof.
destruct region as[base|key];cbn[builder_buffer_binding builder_base builder_end];intros Bound End;[lia|subst key].
rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qz8b7.

Module Qz8b8.
Import Base.
Import panSem.
Import Qz81 Qz630.
Open Scope N_scope.
Lemma reached_return_time {F} root (start:state 64 F) body entry:
reached root start body entry ->clock(snd(evaluate(root,start)))<=clock(snd(evaluate(body,entry))).
Proof. induction 1;[reflexivity|eapply N.le_trans;[exact IHreached|apply child_exit_clock;assumption]]. Qed.
End Qz8b8.

Module Qz8b9.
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
Lemma split_sequence_tail {F} n p(s t:state 64 F):
evaluate(fst(split_sequence n p),s)=(None,t) ->reached p s(snd(split_sequence n p))t.
Proof.
revert p s t;induction n as[|n IH];intros p s t Run.
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root.
- destruct p;try solve[change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply reached_root].
cbn[split_sequence]in *;destruct(split_sequence n p2)as[a b]eqn:Parts;cbn[fst snd]in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[res|]mid]eqn:E;[discriminate Run|].
specialize(IH p2 mid t);rewrite Parts in IH;refine(reached_trans _ _ _ _ _ _ _ (IH Run)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact E].
Qed.
Definition system_body_marker(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")
|_=>false end.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example before_system_fork:forallb(excluded_entry system_body_marker fork_startup)(functions guestAst)=true /\
init_spine system_body_marker fork_startup 13 main_body=true /\
snd(split_sequence 13 main_body)=Seq fork_call post_fork /\system_body_marker sys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_after_fork {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start sys s ->
exists u v ret last,reached Qz1e.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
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
End Qz8b9.

Module Qz8ba.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qzdf Qz54 Qz81 Qze0.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint init_falls_through(p:prog 64):bool:=match p with
|Seq a b=>init_falls_through a && init_falls_through b|While _ b=>init_falls_through b
|StoreByte _ _=>true|_=>all_returns(fun _=>false)p end.
Lemma init_no_return {F} p:init_falls_through p=true ->@return_spec F(fun _=>False)p.
Proof.
induction p;try solve[intro H;lazymatch goal with |- return_spec _ ?q=>exact(@all_returns_sound F (fun _=>false)(fun _=>False)ltac:(intros x K;discriminate K)q H)end].
- intros _ st0 t v E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate.
- cbn[init_falls_through];intros H s t v E;apply andb_true_iff in H as(A & B);rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,s))as[[r|]u]eqn:R;[injection E as -> ->;exact(IHp1 A s t v R)|exact(IHp2 B u t v E)].
- intro H;exact(while_return_spec _ _ _ (IHp H)).
Qed.
Fixpoint initializer_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if init_falls_through a then initializer_target mark b else None
|Dec _ _ _ b=>initializer_target mark b|_=>None end.
Theorem initializer_target_path {F} mark p target:initializer_target mark p=Some target ->
forall root(start s t:state 64 F) ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st t ret At Run;cbn [initializer_target]in Check;
match type of Check with context[if ?x then _ else _]=>destruct x eqn:Marked end;
try solve[injection Check as <-;exists st,t;split;[apply at_mark;exact Marked|auto]|discriminate Check].
- pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[v|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[o z]eqn:Body;injection E as -> _.
destruct(IHp Check root start _ z ret (reached_child _ _ _ _ _ _ At (dec_run _ _ _ _ _ _ V Shape)) Body)as(u & last & Path & R & B).
exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(init_falls_through p1)eqn:A;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]v]eqn:E;[injection Run as -> ->;exfalso;exact(init_no_return p1 A st t ret E)|].
destruct(IHp2 Check root start v t ret(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ E))Run)as(u & last & Path & R & B).
exists u,last;split;[eapply after_seq;eassumption|auto].
Qed.
End Qz8ba.

Module Qz8bb.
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
Fixpoint allocation_prefix (xs:list (mlstring*N))(tail:prog 64):prog 64:=
match xs with []=>tail |(key,n)::more=>Seq(allocate_global_bytes key n)(allocation_prefix more tail) end.
Fixpoint allocation_result (xs:list (mlstring*N))(hp:word 64)(gs:fmap varname(v 64)):word 64*fmap varname(v 64):=
match xs with []=>(hp,gs) |(key,n)::more=>
let next:=heap_next hp(n2w n) in allocation_result more next ((gs |+ (strlit "heap_ptr",ValWord next)) |+ (key,ValWord hp)) end.
Definition allocation_valid (x:mlstring*N):=negb(bool_decide(fst x=strlit "heap_ptr")) && (snd x <? dimword 64).
Theorem returned_allocation_prefix {F} xs tail (s t:state 64 F) hp ret:
List.forallb allocation_valid xs=true ->code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(allocation_prefix xs tail,s)=(Some(panSem.Return ret),t) ->
let '(last,gs):=allocation_result xs hp(globals s) in
exists u,globals u=gs /\heap_ptr_at u last /\w2n hp<=w2n last<=w2n heap_limit /\code u=guest_table /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert s hp;induction xs as[|[key n] xs IH];intros s hp Valid C H Hi E.
- cbn [allocation_result];exists s;repeat apply conj;assumption || reflexivity.
- cbn [List.forallb] in Valid;apply andb_true_iff in Valid as(A & More).
unfold allocation_valid in A;apply andb_true_iff in A as(K & Nn);apply Bool.negb_true_iff in K;apply N.ltb_lt in Nn.
assert(Ne:key<>strlit "heap_ptr") by(intro Eq;subst key;discriminate K);change(n<dimword 64) in Nn.
destruct(returning_sequence (allocate_global_bytes key n) (allocation_prefix xs tail) s t ret eq_refl E) as(b & Alloc & Rest).
destruct(allocate_global_layout s b key n hp C H Hi Nn Alloc) as(Room & High & Al & G).
set(next:=heap_next hp(n2w n)) in *.
assert(Hb:heap_ptr_at b next).
{ unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
pose proof(IH b next More (eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C) Hb High Rest) as Suf.
cbn [allocation_result];fold next;rewrite <-G;destruct(allocation_result xs next(globals b)) as[last gs].
destruct Suf as(u & Gu & Ptr & Range & Code & End);exists u;repeat apply conj;assumption || lia.
Qed.
End Qz8bb.

Module Qz8bc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Definition system_target_globals:=List.map strlit ["beacon_roots_address";"history_storage_address";"withdrawal_request_address";
"consolidation_request_address";"builder_deposit_address";"builder_exit_address"].
Definition target_allocation k(p:prog 64):=match p with
|Seq(Call(Some(Some(Global,g),None)) f [Const n]) _=>bool_decide(k=g)&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)
|_=>false end.
Definition target_suffix k:=match initializer_target(target_allocation k)fork_code with Some(Seq _ tail)=>tail|_=>Skip end.
Lemma installed_slot_prefix key:List.In key system_target_globals ->
initializer_target(target_allocation key)fork_code=Some(Seq(allocate_global_bytes key 24)(target_suffix key)).
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity. Qed.
Definition verify_target_init k:bool:=
let tail:=target_suffix k in let site:=Seq(allocate_global_bytes k 24)tail in
forallb(excluded_entry(target_allocation k)Qz3ad.writer_family)(functions guestAst) &&
forallb(excluded_entry(target_allocation k)init_only)(functions guestAst) &&
forallb(entry_ok k after_fork_routine)(functions guestAst) &&
keeps_key k after_fork_routine tail && arena_check fork_floor_env tail &&
negb(bool_decide(k=strlit "heap_ptr")) && target_allocation k site.
Example verify_system_target_allocations:forallb verify_target_init system_target_globals=true.
Proof. vm_compute;reflexivity. Qed.
Definition allocated_target {F}(k:mlstring)(s:state 64 F):=exists ptr,
FLOOKUP(globals s)k=Some(ValWord ptr) /\sourceBase<=w2n ptr /\allocated_through(w2n ptr+24)(globals s).
Theorem returned_fork_target {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->allocated_target key t.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|split;[exact Low|]].
exact(credit_check_sound _ (unrelated_heap_floor _) _ (fork_floor_sound _) _ Effects v last _ Mv Floor Tail Logic.I).
Qed.
End Qz8bc.

Module Qz8bd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17c Qz3 Qz5 Qz1e Qz81 Qze1 Qz31e Qz31f Qz32a Qz4a6 Qz3b8 Qz4f9 Qz8bc Qz318 Qz18 Qz2f1 Qz5bd ProtectedGlobal Qz173 Qz32b.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation checked_name:=(strlit "process_checked_system_transaction").
Local Abbreviation unchecked_name:=(strlit "process_unchecked_system_transaction").
Definition system_header (is_checked:bool)(p:prog 64):=match p with
|Seq(Call _ f _)(DecCall _ _ g _ tail)=>bool_decide(f=strlit "state_fresh_tx")&&bool_decide(g=strlit "ext_code_of")&&
match tail with Seq _ _=>is_checked|DecCall _ _ _ _ _=>negb is_checked|_=>false end
|_=>false end.
Definition sys_name is_checked f:=bool_decide(f=if is_checked:bool then checked_name else unchecked_name).
Lemma system_caller_checks b:
forallb(declaration_origin(system_header b)(sys_name b))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(system_header b)(fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;split;reflexivity. Qed.
Definition local_forward(p:prog 64):=match p with DecCall _ _ f (Var Local k::_) _|Call _ f (Var Local k::_)=>
bool_decide(f=unchecked_name)&&bool_decide(k=target)|_=>false end.
Definition forward_site:=List.hd Skip(guest_sites local_forward Qz1e.entry_call).
Definition forward_path:=spine_route local_forward checked.
Example system_forward_ancestry:
guest_sites local_forward Qz1e.entry_call=[forward_site] /\
unique_route forward_path local_forward checked forward_site /\slot_route target forward_path checked=true /\
forallb(fun k=>keeps_key k after_fork_routine checked)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition permitted_argument is_checked scope k:bool:=
match scope with Global=>existsb(fun g=>bool_decide(g=k))system_target_globals
|Local=>negb is_checked&&bool_decide(k=target) end.
Definition invalid_system_call is_checked(p:prog 64):=let classify f args:=
sys_name is_checked f && negb(match args with Var scope k::_=>permitted_argument is_checked scope k|_=>false end)in
match p with Call _ f args|DecCall _ _ f args _=>classify f args|_=>false end.
Lemma classified_calls b:forallb(excluded_entry(invalid_system_call b)(fun _=>true))(functions guestAst)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.
Lemma system_actual_site {F} (b:bool)(start s:state 64 F) p args:
code start=guest_table ->reached Qz1e.entry_call start p s ->
calls_here p(if b then checked_name else unchecked_name)args ->
exists scope k rest,args=Var scope k::rest /\permitted_argument b scope k=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (classified_calls b) Qz1e.entry_call start p s C ltac:(destruct b;reflexivity) At)as Good.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[invalid_system_call]in Good;
assert(Name:sys_name b(if b then checked_name else unchecked_name)=true)by(destruct b;reflexivity);
rewrite Name in Good;cbn[andb]in Good;apply Bool.negb_false_iff in Good.
all:destruct args as[|arg rest];[discriminate Good|destruct arg;try discriminate Good;do 3 eexists;split;[reflexivity|exact Good]].
Qed.
End Qz8bd.

Module Qz8be.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17c Qz4ff Qz8bd Qz3 Qz5 Qz1e Qz81 Qze1 Qz31e Qz32a Qz31f Qz4a6 Qz4f9 Qz3b8 Qz8bc Qz318 Qz18 Qz5bd ProtectedGlobal Qz173 Qz32b Qzef Qz1 Qze3.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Definition system_callee(b:bool):=if b then checked else unchecked.
Lemma system_first_argument {F}(b:bool)(s:state 64 F)scope key rest ls rt ptr:
code s=guest_table ->Qz81.entry_call s(if b then ch else un)(Var scope key::rest)(system_callee b)ls rt ->
has_word(set_locals ls(dec_clock s))target ptr ->eval s(Var scope key)=Some(ValWord ptr).
Proof.
intros C(vs & A & L & _) Ptr;cbn [extra.OPT_MMAP]in A.
destruct(eval s(Var scope key))as[val|]eqn:Read;[|discriminate A].
destruct(extra.OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C in L;destruct b.
- assert(Fn:FLOOKUP guest_table ch=Some([(target,One)],(checked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L].
subst ls;change(Some val=Some(ValWord ptr)) in Ptr;exact Ptr.
- assert(Fn:FLOOKUP guest_table un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as Loc _|discriminate L];subst ls.
destruct vals as[|v1 [|v2 rem]];change(Some val=Some(ValWord ptr))in Ptr;exact Ptr.
Qed.
Lemma incoming_target_binding {F} (b:bool)(start u:state 64 F) ptr:
code start=guest_table ->reached Qz1e.entry_call start(system_callee b)u ->has_word u target ptr ->
exists site caller scope key rest,reached Qz1e.entry_call start site caller /\
calls_here site(if b then ch else un)(Var scope key::rest) /\permitted_argument b scope key=true /\
eval caller(Var scope key)=Some(ValWord ptr) /\globals u=globals caller.
Proof.
intros C At Ptr;destruct(system_caller_checks b)as(D & Parents).
destruct(reached_incoming (system_header b)(fun _=>false)(sys_name b) D Parents Qz1e.entry_call start u (system_callee b)
C ltac:(destruct b;reflexivity) ltac:(destruct b;reflexivity) At ltac:(destruct b;reflexivity))
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold sys_name in Name;apply bool_decide_spec in Name;subst fn.
destruct(system_actual_site b start caller site args C Visit Here)as(scope & key & rest & -> & Good).
exists site,caller,scope,key,rest;split;[exact Visit|split;[exact Here|split;[exact Good|split;[|reflexivity]]]].
exact(system_first_argument b caller scope key rest ls rt ptr (path_code _ _ C _ _ Visit) Enter Ptr).
Qed.
Lemma permitted_system_global b k:permitted_argument b Global k=true ->List.In k system_target_globals.
Proof. intro H;apply existsb_exists in H as(g & In & Eq);apply bool_decide_spec in Eq;now subst. Qed.
Theorem system_target_origin {F}(start s:state 64 F)ptr:
code start=guest_table ->reached Qz1e.entry_call start unchecked s ->has_word s target ptr ->
exists key,List.In key system_target_globals /\FLOOKUP(globals s)key=Some(ValWord ptr).
Proof.
intros C At Ptr;destruct(incoming_target_binding false start s ptr C At Ptr)as(site & caller & scope & key & rest & Visit & Here & Good & Arg & G).
destruct scope.
- change(bool_decide(key=target)=true)in Good;apply bool_decide_spec in Good;subst key.
assert(Mat:local_forward site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct system_forward_ancestry as(Catalog & Unique & Safe & Stable).
pose proof(reached_selected _ _ _ _ _ C Visit Mat)as Member;rewrite Catalog in Member;destruct Member as[<-|[]].
destruct(recover_route _ _ _ _ _ _ Unique C Visit)as(entry & Entry & Steps).
pose proof(lexical_slot _ _ _ _ target entry caller Unique Safe (path_code _ _ C _ _ Entry) Steps)as Slot.
change(FLOOKUP(locals caller)target=Some(ValWord ptr))in Arg;rewrite Slot in Arg.
destruct(incoming_target_binding true start entry ptr C Entry Arg)as(p & u & sc & k & args & V & Call & Allow & A & Gl).
destruct sc;[discriminate Allow|].
pose proof(permitted_system_global true k Allow)as Key;exists k;split;[exact Key|].
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations k Key)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite G,(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Entry)
((proj1(forallb_forall _ _))Stable k Key)(route_reaches _ _ _ _ _ Steps))),Gl;exact A.
- exists key;split;[exact(permitted_system_global false key Good)|rewrite G;exact Arg].
Qed.
End Qz8be.

Module Qz8bf.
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
Import Qz65a Qz672 Qz670 Qz66f Qz662.
Import Qz673 Qz676 Qz655.
Import Qz690.
Section UnionFootprint.
Context {F:Type}(initial start:state 64 F)(src dst:word 64)(size stride lanes:N)(segments:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1e.entry_call initial union_body start.
Hypothesis S:has_word start(strlit "src")src.
Hypothesis D:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End UnionFootprint.
End Qz8bf.

Module Qz8c0.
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
Definition segment_coverage (small large:word 64->N->Prop):=
forall b len a,small b len ->contained_word b len a ->exists c n,large c n /\contained_word c n a.
Lemma source_cover {F}(s:state 64 F) src size small large:
source_view src size small s ->segment_coverage small large ->source_view src size large s.
Proof.
intros View Cover t Dom Same.
destruct(View t Dom ltac:(intros b n a H A;destruct(Cover b n a H A) as(c & len & C & W);exact(Same c len a C W))) as(cnt & Count & Rows).
exists cnt;split;[exact Count|];intros i I.
destruct(Rows i I) as(ks & stride & ord & leaf & K & S & O & V & Fits & Words).
exists ks,stride,ord,leaf;repeat first[split;[assumption|]|exact Fits].
intros a W;destruct(Words a W) as(b & n & B & A);exact(Cover b n a B A).
Qed.
Theorem empty_source_view {F}(s:state 64 F) src size (segments:word 64->N->Prop):
w2n src+88<=dimword 64 ->leaf_table_slot s src 24 (n2w 0) ->
(exists b n,segments b n /\contained_word b n (src+n2w 24)%w) ->source_view src size segments s.
Proof.
intros Fit [D V] (b & n & B & A) t Dom Same;exists(n2w 0);split.
- split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite(Same b n _ B A);exact V].
- intros i I;change(w2n i<0) in I;lia.
Qed.
Theorem allocated_source_view {F}(s:state 64 F) src ks ns ord size stride lanes cap pos next segments:
ready_routed_table s src ks ns ord size stride cap pos next ->w2n next<=cap ->aligned 3 ks ->stride=8*lanes ->
segment_coverage(table_segment src ks ns ord cap stride)segments ->source_view src size segments s.
Proof.
intros R Nx Al St Cov;eapply source_cover;[|exact Cov].
apply(routed_source_view s src ks ns ord size stride lanes cap pos next _ R Nx Al St);unfold table_segment;auto.
Qed.
End Qz8c0.

Module Qz8c1.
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
Definition table_cell tab ks ns ord cap stride (a:word 64):=
exists b len,table_segment tab ks ns ord cap stride b len /\contained_word b len a.
Definition routed_table_assertion {F}(st:state 64 F) (tab ks ns ord:word 64) (size stride lanes cap:N) (pos next:word 64)
(Nx:w2n next<=cap)(Al:aligned 3 ks)(Step:stride=8*lanes)(Width:table_key_width size):heap_assertion.
Proof.
refine {|cells:=table_cell tab ks ns ord cap stride;
holds:=fun mem=>ready_routed_table (set_memory mem st) tab ks ns ord size stride cap pos next|}.
intros m m' Same R;apply(frame_routed_table (set_memory m st)(set_memory m' st) tab ks ns ord size stride lanes cap pos next R Nx Al Step Width eq_refl eq_refl).
intros b len a Reg Word;apply Same;exists b,len;auto.
Defined.
End Qz8c1.

Module Qz8c2.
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
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Local Abbreviation new_body := (function_body guestFn_htab_new).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Definition record_table_load name off:exp 64:=panLang.Load One(global_field name(n2w off)).
Definition direct_union off:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[record_table_load(strlit "bs")off;record_table_load(strlit "ts")off].
Definition direct_union_order:list N:=[24;8;40;16;48].
Definition after_direct_unions:=match function_body guestFn_merge_tx_into_block with
Seq _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))=>tail|_=>panLang.Skip end.
Example installed_union_order:function_body guestFn_merge_tx_into_block=
fold_right(fun off tail=>Seq(direct_union off)tail)after_direct_unions direct_union_order.
Proof. reflexivity. Qed.
Lemma record_table_loaded {F}(s:state 64 F) name base off tab:
FLOOKUP(globals s)name=Some(ValWord base) ->leaf_table_slot s base off tab ->
eval s(record_table_load name off)=Some(ValWord tab).
Proof.
intros G (D & H);change(eval s(gas_load name off)=Some(ValWord tab)).
apply(read_stored_scalar s (gas_addr name off) _ tab (gas_address_eval s _ base off G) D H).
Qed.
Lemma direct_union_return {F}(s t:state 64 F) off bs ts src dst:
code s=guest_table ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
leaf_table_slot s bs off dst ->leaf_table_slot s ts off src ->evaluate(direct_union off,s)=(None,t) ->
exists en finish ret,child_run(direct_union off)s union_body en /\
has_word en(strlit "dst")dst /\has_word en(strlit "src")src /\state_frame en=state_frame s /\
evaluate(union_body,en)=(Some(panSem.Return ret),finish) /\state_frame t=state_frame finish.
Proof.
intros Code B T Dest Source Run;destruct(returning_local_call s t None _ _ Run) as(p & ls & sh & ret & fin & Enter & E & Frame & _).
pose proof Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ bs off dst B Dest),(record_table_loaded s _ ts off src T Source) in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,union_decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?x)=_=>exists x,fin,ret end;split;[eapply called_run;exact Enter|].
repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qz8c2.

Module Qz8c3.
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
Definition mark_read_call off key:prog 64:=Call(Some(None,None))(strlit "htab_set")
[record_table_load(strlit "ts")off;Var Local(strlit key);panLang.Const(n2w 1)].
Definition after_account_mark body:=match body:prog 64 with Seq _ tail=>tail|_=>Skip end.
Example installed_account_marks:
function_body guestFn_get_account_optional=Seq(mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_account_optional)) /\
function_body guestFn_get_pre_state_account_optional=Seq(mark_read_call 8 "addr")(after_account_mark(function_body guestFn_get_pre_state_account_optional)).
Proof. split;reflexivity. Qed.
Lemma returning_mark_read {F}(s t:state 64 F) off name base src key:
code s=guest_table ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) ->
leaf_table_slot s base off src ->has_word s(strlit name)key ->evaluate(mark_read_call off name,s)=(None,t) ->
exists en fin ret,has_word en(strlit "t")src /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1) /\
state_frame en=state_frame s /\evaluate(setter,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros C G Cell Key Run;destruct(returning_local_call s t None _ _ Run) as(p & ls & sh & ret & fin & (vs & Args & Lookup & Tick) & E & Frame & _).
cbn [extra.OPT_MMAP] in Args;rewrite(record_table_loaded s _ base off src G Cell) in Args.
change(eval s(Var Local(strlit name))) with (FLOOKUP(locals s)(strlit name)) in Args.
unfold has_word in Key;rewrite Key in Args;cbn [eval] in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One))) by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>exists st,fin,ret end;repeat first[split;[reflexivity|]|split;[exact E|]|exact Frame].
Qed.
End Qz8c3.

Module Qz8c4.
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
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition system_after_new:=match function_body guestFn_process_unchecked_system_transaction with Seq _ q=>q|_=>Skip end.
Definition fresh_tx_call:prog 64:=Call(Some(None,None))(strlit "state_fresh_tx")[].
Lemma unary_return_entry {F}(s t:state 64 F) bind sh fn key tail callee psh val ret:
FLOOKUP(code s)fn=Some([(strlit "addr",One)],(callee,psh)) ->has_word s key val ->
evaluate(DecCall bind sh fn [Var Local key]tail,s)=(Some(panSem.Return ret),t) ->
exists en fin v,has_word en(strlit "addr")val /\state_frame en=state_frame s /\evaluate(callee,en)=(Some(panSem.Return v),fin).
Proof.
intros Decl K Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & p & ls & rt & v & z & u & Args & Lookup & Entry & _).
cbn [extra.OPT_MMAP eval] in Args;unfold has_word in K;rewrite K in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Entry with evaluate(_,?st)=_=>exists st,z,v end;split;[reflexivity|split;[reflexivity|exact Entry]].
Qed.
End Qz8c4.

Module Qz8c5.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7.
Import Qz6a8 Qz385 Qz63 Qz9f.
Definition tx_rows:list record_table:=[
Build_record_table 8 20 24 32; Build_record_table 16 20 24 32;
Build_record_table 24 52 56 32; Build_record_table 32 20 24 8;
Build_record_table 40 52 56 8; Build_record_table 48 32 32 8;
Build_record_table 56 20 24 8; Build_record_table 64 52 56 8].
Definition reset_journal:prog 64:=Seq(Assign Global(strlit "journal_n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0))).
Definition tx_record_init:=match tx_rows with []=>reset_journal|r::rs=>record_bind (strlit "ts")r (fold_right(record_chain(strlit "ts"))reset_journal rs) end.
Example tx_initializer_shape: fresh_tail=Seq(panLang.Store(global_field(strlit "ts")(n2w 0))(Var Global(strlit "bs")))tx_record_init.
Proof. reflexivity. Qed.
Lemma reset_journal_records {F}:@record_tail_contract F(strlit "ts")72 [] reset_journal.
Proof.
intros s t base hp ret M Ts Ptr Al Low Base Limit Run.
destruct(returning_sequence (Assign Global(strlit "journal_n")(panLang.Const(n2w 0))) _ s t ret eq_refl Run) as(u & A & B).
rewrite evaluate_eqn in A;cbn [evaluate_body eval] in A;destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn [evaluate_body eval] in B;injection B as _ <-.
exists hp;split;[change(FLOOKUP ((globals s)|+(strlit "journal_n",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord hp));rewrite FLOOKUP_UPDATE;exact Ptr|].
split;[exact Al|split;[lia|split;[change(w2n hp<=w2n hp);lia|reflexivity]]].
Qed.
Theorem checked_tx_rows {F}:@record_tail_contract F(strlit "ts")72 tx_rows tx_record_init.
Proof.
assert(C:plan_fields_ok 72 tx_rows=true) by(vm_compute;reflexivity).
unfold tx_rows,tx_record_init;cbv iota beta zeta.
apply record_bind_sound;[now left|vm_compute;reflexivity|exact(planned_offsets 72 tx_rows C)|
exact(proj1(proj2(proj2(plan_head _ _ _ C))))|].
apply checked_record_chain;[now left|vm_compute;reflexivity|apply reset_journal_records].
Qed.
End Qz8c5.

Module Qz8c6.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7.
Import Qz6a8 Qz63 Qz9f.
Import Qz8c5 Qz385 Qz51 Qz8f.
Import Parameters.
Theorem heap_transaction_record_tables {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_state_fresh_tx,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\exists stop,
heap_ptr_at t stop /\aligned 3 stop /\w2n hp+72<=w2n stop<=w2n heap_limit /\
records_in_order t hp (heap_next hp(n2w 72)) stop tx_rows.
Proof.
intros M Ptr [Low Fit] E;set(first:=Call(Some(Some(Global,ts_key),None))(strlit "alloc")[Const(n2w 72:word 64)]).
change(evaluate(Seq first fresh_tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence first fresh_tail s t ret eq_refl E) as (u & Allocate & Finish).
unfold first in Allocate;rewrite evaluate_eqn in Allocate;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in Allocate.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72:word 64)]) as [[pc [ls sh]]|] eqn:L;[|discriminate Allocate];destruct(clock s=?0) in Allocate;[discriminate Allocate|];rewrite fix_clock_evaluate in Allocate.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:Call;[destruct r|];try discriminate Allocate.
destruct(negb _) in Allocate;[discriminate Allocate|];destruct(is_valid_value _ _ _ _) in Allocate;[injection Allocate as <-|discriminate Allocate].
rewrite(proj1 M) in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as(w & Args & Arg & ->).
injection Args as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z (n2w 72) v (proj1 M) Arg Call)
as(base & At & Room & Limit & -> & Mem & Glob).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At.
unfold heap_ptr_at in Ptr;rewrite Ptr in At;injection At as <-;specialize(Room Fit).
lazymatch type of Finish with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Mb:mapped bound) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M).
assert(Ts:FLOOKUP(globals bound)ts_key=Some(ValWord hp)) by (unfold bound;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Heap:heap_ptr_at bound (heap_next hp(n2w 72))).
{ unfold heap_ptr_at,bound;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 72))));rewrite Glob,FLOOKUP_UPDATE;reflexivity. }
assert(A:aligned 3 (heap_next hp(n2w 72))) by apply aligned_align.
change(w2n(n2w 72:word 64)) with 72 in Room.
assert(Binding:FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp)).
{ rewrite(run_keeps_key (strlit "ts") field_constructors (record_constructors_closed _ (or_introl eq_refl)) (fresh_tail,bound)
(proj1 Mb) ltac:(vm_compute;reflexivity) _ _ Finish);exact Ts. }
split;[exact Binding|].
rewrite tx_initializer_shape in Finish.
destruct(return_after_store _ _ _ _ _ _ Finish) as(mid & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & G).
unfold heap_ptr_at in Heap.
destruct(checked_tx_rows mid t hp (heap_next hp(n2w 72)) ret (mapped_preserved _ _ _ _ Store Mb)
ltac:(rewrite G;exact Ts) ltac:(unfold heap_ptr_at;rewrite G;exact Heap) A ltac:(lia) Room Limit Tail)
as(stop & H & Al & End & Rows & _).
exists stop;split;[exact H|split;[exact Al|split;[lia|exact Rows]]].
Qed.

(* The transaction read-set and overlay both use capacity 64 (record_half is 32). *)
End Qz8c6.

Module Qz8c7.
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
Import Qz2ac Qz8c6 Qz6a5 Qz8c5 Qz6a6 Qz6a8 Qz8f.
Definition fresh_tx_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Definition fresh_tx_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Example fresh_tx_writers_exclusion:forallb(excluded_entry fresh_tx_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example fresh_tx_init_exclusion:forallb(excluded_entry fresh_tx_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem fresh_tx_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
fresh_tx_site p=true ->reached Qz1e.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach fresh_tx_site init_only fresh_tx_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel fresh_tx_site fresh_tx_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Theorem reached_fresh_tx_records {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start fresh_tx_call s ->
evaluate(fresh_tx_call,s)=(None,t) ->
exists base stop,FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.
End Qz8c7.

Module Qz8c8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516 Qz51e.
Definition low_five (w:word 64):=w2n w mod 32.
Lemma low_five_nat n:low_five(n2w n)=n mod 32.
Proof.
unfold low_five;rewrite w2n_n2w;set(d:=dimword 64).
pose proof(N.div_mod n d ltac:(unfold d;discriminate)) as D.
replace n with (n mod d + ((n/d)*576460752303423488)*32) at 2 by(unfold d in *;change(dimword 64) with 18446744073709551616 in *;lia).
rewrite N.mod_add by lia;reflexivity.
Qed.
Lemma low_five_add (a b:word 64):low_five(a+b)%w=(low_five a+low_five b) mod 32.
Proof. unfold word_add;rewrite low_five_nat;unfold low_five;apply N.add_mod;lia. Qed.
Lemma low_five_stride (i:word 64):low_five(i*n2w 32)%w=0.
Proof. unfold word_mul;rewrite low_five_nat;change((w2n i*32)mod 32=0);apply N.mod_mul;lia. Qed.
End Qz8c8.

Module Qz8c9.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz159.
Import Qz15a Qz9e Qz4d.
Import Qz50b Qz50a.
Import Qz50c Qz8c8.
Import alignment.
Lemma aligned_heap_next_words p chunks:w2n p mod 8=0 ->w2n p+8*chunks+7<dimword 64 ->
w2n(heap_next p(n2w(8*chunks)))=w2n p+8*chunks.
Proof.
intros A Room;unfold heap_next;rewrite w2n_align;unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64)) with 7.
change(dimword 64) with 18446744073709551616 in *;change(2^3) with 8;rewrite !N.mod_small by lia.
pose proof(N.div_mod(w2n p)8 ltac:(lia));pose proof(N.div_mod(w2n p+(8*chunks+7))8 ltac:(lia));pose proof(N.mod_lt(w2n p+(8*chunks+7))8 ltac:(lia));lia.
Qed.
End Qz8c9.

Module Qz8ca.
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

Theorem first_mark_keeps_later_row {F}(s t:state 64 F) owner hp src frontier dst stop first later name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->heap_ptr_at s hp ->
88<=w2n owner -> w2n owner+72<=w2n src -> w2n frontier<=w2n dst ->
w2n stop<=w2n hp<=w2n heap_limit ->record_offset later+8<=72 ->
stored_record_table s owner src frontier first ->stored_record_table s owner dst stop later ->
has_word s(strlit name)key ->evaluate(mark_read_call(record_offset first)name,s)=(None,t) ->
globals t=globals s /\stored_record_table t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff (Slot & Sh & First) (Field & Dh & Later) Key Mark.
destruct(returning_mark_read s t _ _ owner src key (proj1 M) G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(empty_owned_table(state_frame s)frontier src (record_key_size first)(record_stride first) no_segments)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hp:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(empty_table_set_ready en fin src (n2w 1) (record_key_size first)(record_stride first) ks ns ord
(n2w 0) cap (Word(n2w 1)) rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia) Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,contained_word base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(setter_segment_frame en fin src ks ns ord (n2w 0) (record_key_size first)(record_stride first) cap (n2w 1) hp key
(n2w 1) rv base bytes Me Hp ltac:(lia) (proj2 Bound) ltac:(unfold cap;lia) T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold table_outside_segment,segment_apart;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
split;[change(globals(state_frame t)=globals(state_frame s));rewrite Exit,<-Entry;exact Gl|].
destruct Field as(D & WordAt);split.
- split;[rewrite Dom;exact D|]. unfold gas_cell;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+ exact WordAt.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(empty_header_transport s t stop stop dst _ _ _ Later (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply(Frame dst 88);try lia.
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz8ca.

Module Qz8cb.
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
Theorem fresh_record_geometry {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
exists base stop,88<=w2n base /\ w2n(heap_next base(n2w 72))=w2n base+72 /\ FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+72<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 72)) stop tx_rows.
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(fresh_tx_site_heap start s Qz8c7.fresh_tx_call M B eq_refl Site) as(base & Ptr & Low & Fit & Al).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some []=Some vs) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(heap_transaction_record_tables st u base v Ms Ptr (conj Low Fit) Exec) as(Ts & stop & H & A & R & Rows) end.
exists base,stop;split;[unfold sourceBase in Low;lia|split].
- change 72 with (8*9);apply aligned_heap_next_words;[apply aligned_w2n in Al;exact Al|change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia].
- split;[exact Ts|split;[exact H|split;[exact A|split;[exact R|]]]].
exact(records_ignore_locals u (set_locals(locals s)u) _ _ _ _ eq_refl Rows).
Qed.

Lemma ordered_row_member {F}(s:state 64 F) owner lo hi rows row:
List.In row rows -> records_in_order s owner lo hi rows ->
exists tab stop,w2n lo<=w2n tab /\stored_record_table s owner tab stop row /\w2n stop<=w2n hi.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Mem Rows;[contradiction|].
destruct Rows as(tab & stop & L & Table & End & More).
destruct Mem as[<-|InTail];[exists tab,stop;auto|].
destruct(IH stop InTail More)as(q & last & Next & Own & Bound).
destruct Table as(_ & Size & _);exists q,last;split;[lia|auto].
Qed.
End Qz8cb.

Module Qz8cc.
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
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qzef Qz4a6 Qz3b8 Qz8c4 Qz3b7 Qz8cb Qz8c5 Qz32b.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_ext_tail:=local_tail system_after_new.
Definition path_after_ext:=spine_route system_route_mark system_ext_tail.
Example system_prefix_to_out:unique_route(seq_second::binding_tail::path_after_ext)system_route_mark system_body system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma ext_return_mark {F}(ex ef:state 64 F) target ev:
code ex=guest_table ->has_word ex(strlit "addr")target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
exists mark done_,has_word mark(strlit "addr")target /\state_frame mark=state_frame ex /\
evaluate(mark_read_call 8 "addr",mark)=(None,done_) /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),done_)=(Some(panSem.Return value),result).
Proof.
intros Cex A Call.
assert(Get:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One))) by(vm_compute;reflexivity).
assert(Opt:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One))) by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail(function_body guestFn_ext_code_of)),ex)=(Some(panSem.Return ev),ef)) in Call.
destruct(unary_return_entry ex ef _ _ _ _ _ _ _ target ev ltac:(rewrite Cex;exact Get) A Call)
as(get & gf & gv & B & G & Call2).
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(function_body guestFn_get_account)),get)=(Some(panSem.Return gv),gf)) in Call2.
assert(Cget:code get=guest_table) by(change(code(state_frame get)=guest_table);rewrite G;exact Cex).
destruct(unary_return_entry get gf _ _ _ _ _ _ _ target gv ltac:(rewrite Cget;exact Opt) B Call2)
as(mark & fin & rv & K & Entry & Body).
rewrite(proj1 installed_account_marks) in Body.
destruct(returning_sequence (mark_read_call 8 "addr") _ _ _ _ eq_refl Body) as(done_ & Mark & Tail).
exists mark,done_;split;[exact K|split;[now rewrite Entry,G|split;[exact Mark|eauto]]].
Qed.

Theorem reached_system_first_read_target {F}(start wrapper:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start system_route wrapper ->
exists sys mid ex ef target ev mark after,
reached Qz1e.entry_call start system_body sys /\follows_route(seq_second::binding_tail::path_after_ext)system_body sys system_route wrapper /\evaluate(Qz8c4.fresh_tx_call,sys)=(None,mid) /\
state_frame ex=state_frame mid /\evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
has_word sys(strlit "target")target /\has_word mark(strlit "addr")target /\state_frame mark=state_frame mid /\evaluate(mark_read_call 8 "addr",mark)=(None,after) /\
exists result value,evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return value),result).
Proof.
intros C Site;destruct(recover_route _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::path_after_ext)
(Seq Qz8c4.fresh_tx_call system_after_new)sys system_route wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)
mid system_ext_tail z)in Binding.
assert(Cm:code mid=guest_table)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(path_code _ _ C _ _ At))end).
assert(Decl:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(shaped_one target_arg (eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
destruct(ext_return_mark entry fin target v Cm eq_refl E)as(mark & after & K & Same & Mark & Tail);
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:has_word sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold has_word;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;assumption.
Qed.
End Qz8cc.

Module Qz8cd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz1c1 Qz1c0 Qz785.
Theorem fresh_environment_words {F}(s t:state 64 F) te ret:
code s=guest_table ->heap_ptr_at s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\zero_words_before t te 25.
Proof.
intros C H Align Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;unfold heap_ptr_at in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hp;rewrite H in Hp;injection Hp as <-.
split;[reflexivity|].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
change(zero_words_before z te 25).
refine(zeroed_word_range 200 _ z te _ ltac:(vm_compute;reflexivity) eq_refl _ _ Align Fit Clear).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord te) |+ (strlit "n",ValWord(n2w 200)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Corollary fresh_environment_authorizations {F}(s t:state 64 F) te ret:
code s=guest_table ->heap_ptr_at s te ->aligned 3 te ->w2n te+200<=dimword 64 ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord te /\gas_cell t te 152=panSem.Word(n2w 0).
Proof.
intros C H A Room Run;destruct(fresh_environment_words s t te ret C H A Room Run)as[Result Words].
split;[exact Result|exact(Words 19 eq_refl)].
Qed.
End Qz8cd.

Module Qz8ce.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Import Qz4b7 Qz4a6 Qz4a5 Qz8cd.
Definition system_environment_setup:=match find_binding(strlit "te")(function_body guestFn_process_unchecked_system_transaction)
with Some(DecCall _ _ _ _ b)=>b|_=>Skip end.
Definition environment_store_steps:=List.repeat seq_second 5.
Section Setup.
Context {F:Type}(te sender target:word 64).
Definition setup_fields (s:state 64 F):=has_word s(strlit "te")te /\ has_word s(strlit "target")target /\
FLOOKUP(globals s)(strlit "vm_system_address")=Some(ValWord sender) /\heap_ptr_at s(heap_next te(n2w 200)) /\gas_cell s te 152=panSem.Word(n2w 0).
Definition setup_phase ds p:=forall s t,setup_fields s ->follows_route ds p s system_constructor t ->setup_fields t.
Lemma setup_store_step ds p off rhs:off<=88 ->p<>Store(increment(strlit "te")(n2w off))rhs ->
w2n te+200<=dimword 64 ->
(forall s v,setup_fields s ->eval s rhs=Some v ->N.of_nat(List.length(flatten v))<=4) ->
setup_phase ds p ->setup_phase(seq_second::ds)(Seq(Store(increment(strlit "te")(n2w off))rhs)p).
Proof.
intros Small Diff Room Width More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
destruct H as(T & K & G & Heap & Z);apply(More u last);[|exact Tail].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as[L Gl];
destruct(bounded_store_effect _ _ s u None _ 32 (increment_eval s _ te(n2w off)T)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v V;pose proof(Width s v (conj T(conj K(conj G(conj Heap Z)))) V);lia) W)as(_ & Keep) end.
unfold setup_fields,has_word,gas_cell,heap_ptr_at in *;rewrite L,Gl,Keep;[auto|right;rewrite !frame_slot_offset by lia;lia].
Qed.
Lemma quad_setup_width (s:state 64 F)a v:eval s(panLang.Load(Comb[One;One;One;One])a)=Some v ->
N.of_nat(List.length(flatten v))<=4.
Proof.
cbn[eval];destruct(eval s a)as[[[w]| |]|];intro E;try discriminate E.
destruct(is_wf_shape _ _)eqn:Q in E;try discriminate E.
pose proof((proj1 mem_loads_some_shape_eq) _ _ _ _ _ _ E)as Sh.
assert(Len:forall(xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)
by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,length_flatten_eq_size_of_shape;rewrite Sh;reflexivity.
Qed.
Lemma initialized_setup_fields:w2n te+200<=dimword 64 ->setup_phase environment_store_steps system_environment_setup.
Proof.
intro Room;unfold system_environment_setup,environment_store_steps;cbn[List.repeat].
repeat first [apply setup_store_step;[lia|discriminate|exact Room| |]|
solve[intros s v (T & K & G & Z) E;first[change(FLOOKUP(globals s)(strlit "vm_system_address")=Some v)in E;rewrite G in E;injection E as <-;change(1<=4);lia
|change(FLOOKUP(locals s)(strlit "target")=Some v)in E;unfold has_word in K;rewrite K in E;injection E as <-;change(1<=4);lia
|eapply quad_setup_width;exact E|injection E as <-;change(1<=4);lia]]].
intros s t H (_ & <-);exact H.
Qed.
End Setup.
End Qz8ce.

Module Qz8cf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Import Qz4b7 Qz4a6 Qz4a5 Qz8cd.
Import alignment.
Import SourceSemantics.
Import Qz8ce Qz785 Qz784 Qz2f2 Qz197 Qz3de Qz450 Qz23 Qz2ac Qz4f9 Qz8cc.
Definition system_environment_bind:=DecCall(strlit "te") One(strlit "te_new")[]system_environment_setup.
Definition environment_to_message:=binding_tail::environment_store_steps.
Definition system_message_binding:=path_mark system_to_message system_route_mark.
Example environment_message_route:unique_route environment_to_message system_message_binding system_environment_bind system_constructor.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma environment_allocation_fits {F}(s t:state 64 F)te ret:
code s=guest_table ->heap_ptr_at s te ->w2n te<=scratchStart ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
w2n te+200<=w2n(heap_next te(n2w 200))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(p & Old & Space & Lim & _) end.
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Opaque guestAst.
Theorem constructed_system_environment input ctxt s0 k last target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start system_constructor last ->
has_word last(strlit "target")target ->
exists te,has_word last(strlit "te")te /\sourceBase<=w2n te /\w2n te+200<=scratchStart /\aligned 3 te /\
gas_cell last te 152=panSem.Word(n2w 0) /\heap_ptr_at last(heap_next te(n2w 200)) /\w2n te+200<=w2n(heap_next te(n2w 200)).
Proof.
intros D start At Last.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ environment_message_route (proj1 M) At)as(s & Site & Path).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Target:has_word s(strlit "target")target).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ environment_message_route ltac:(vm_compute;reflexivity) (proj1 Me) Path)in Last;exact Last. }
destruct(transaction_environment_heap start s system_environment_bind M Base eq_refl Site)as(te & Hp & Lo & Hi & Al).
destruct Path as(q & b & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ s b environment_message_route (proj1 Me) Edge)as(pc & ls & rt & ret & z & (vs & Args & Lookup & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn Lookup)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(new_transaction_environment st z ret (proj1 Me) Run)as(p & Old & Eq & Next & Space);
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-;
pose proof(environment_allocation_fits st z te ret (proj1 Me) Hp Hi Run)as Bounds;
destruct(fresh_environment_authorizations st z te ret (proj1 Me) Hp Al ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia) Run)as[-> Zero] end.
lazymatch type of Tail with follows_route _ _ ?entry _ _=>set(b:=entry)in * end.
assert(Rb:reached Qz1e.entry_call start system_environment_setup b)by(eapply reached_child;[exact Site|exact Edge]).
assert(Sender:global_word b(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Rb);change(global_word s0(strlit "vm_system_address")).
eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
destruct Sender as(sender & Sender).
assert(Fields:setup_fields te sender target b).
{ split;[unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split].
- unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Target.
- exact(conj Sender(conj Next Zero)). }
destruct(initialized_setup_fields te sender target ltac:(change(dimword 64)with 18446744073709551616;change(w2n te<=2952790016)in Hi;lia) b last Fields Tail)as(AtTe & _ & _ & HpLast & Value).
exists te;split;[exact AtTe|split;[exact Lo|split;[lia|auto 6]]].
Qed.
End Qz8cf.

Module Qz8d0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz17c Qz4ff Qz8bd Qz3 Qz5 Qz1e Qz81 Qze1 Qz31e Qz32a Qz31f Qz4a6 Qz4f9 Qz3b8 Qz8bc Qz318 Qz18 Qz5bd ProtectedGlobal Qz173 Qz32b Qzef Qz1 Qze3.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation checked:=(function_body guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation target:=(strlit "target").
Local Abbreviation ch:=(strlit "process_checked_system_transaction").
Local Abbreviation un:=(strlit "process_unchecked_system_transaction").
Import Qz8be.
Theorem reached_system_arguments {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start unchecked s ->
exists t d n,has_word s target t /\has_word s(strlit "data")d /\has_word s(strlit "data_n")n.
Proof.
intros C At;destruct(system_caller_checks false)as(D & Parents).
destruct(reached_incoming (system_header false)(fun _=>false)(sys_name false) D Parents Qz1e.entry_call start s (system_callee false)
C eq_refl eq_refl At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold sys_name in Name;apply bool_decide_spec in Name;subst fn.
destruct Enter as(vs & _ & Lookup & _);unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Visit)in Lookup.
assert(Fn:FLOOKUP guest_table un=Some([(target,One);(strlit "data",One);(strlit "data_n",One)],(unchecked,One)))by(vm_compute;reflexivity).
rewrite Fn in Lookup;change (system_callee false) with unchecked in Lookup.
destruct(_ && _)%bool eqn:Shapes in Lookup;[|discriminate Lookup].
pose proof(f_equal (fun x=>match x with Some (_, (l,_))=>l|None=>ls end) Lookup)as Loc;cbn iota beta in Loc;subst ls.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x b xs X Rest];subst;inversion Rest as[|a y b ys Y Tail];subst;inversion Tail as[|a z b zs Z Nil];subst;inversion Nil;subst.
destruct(shaped_one _ (eq_sym X))as[t ->];destruct(shaped_one _ (eq_sym Y))as[d ->];destruct(shaped_one _ (eq_sym Z))as[n ->].
exists t,d,n;repeat split;reflexivity.
Qed.

Import Qz8cc Qz8cf Qz8ce Qz4a5.
Definition before_message:=seq_second::binding_tail::environment_to_message.
Example argument_path:unique_route before_message system_message_binding unchecked system_constructor.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_constructor_inputs {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start system_constructor s ->
exists t d n c len,has_word s target t /\has_word s(strlit "data")d /\has_word s(strlit "data_n")n /\
FLOOKUP(locals s)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord len]).
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ argument_path C At)as(sys & Site & Route).
destruct(reached_system_arguments _ _ C Site)as(t & d & n & T & D & N).
pose proof(path_code _ _ C _ _ Site)as Cs.
assert(Keep:forall key,List.In key [target;strlit "data";strlit "data_n"] ->
FLOOKUP(locals s)key=FLOOKUP(locals sys)key).
{ intros key [<-|[<-|[<-|[]]]];eapply (lexical_slot _ _ _ _ _ _ _ argument_path);first[exact Cs|exact Route|vm_compute;reflexivity]. }
destruct Route as(q & mid & [= <-] & First & q2 & after & [= <-] & Binding & Rest).
assert(Cm:code mid=guest_table)by(eapply child_code;[exact Cs|exact First]).
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local target]system_ext_tail)
mid system_ext_tail after)in Binding.
assert(Ca:code after=guest_table)by(eapply child_code;[exact Cm|exact Binding]).
pose proof(lexical_slot _ _ _ _ (strlit "code") _ _ environment_message_route ltac:(vm_compute;reflexivity) Ca Rest)as KeptCode.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cm Fn L)as Bad;discriminate Bad end.
- match goal with H:shape_of ?v=Comb[One;One] |- _=>destruct(shaped_pair v H)as(c & len & ->)end.
exists t,d,n,c,len;unfold has_word;rewrite (Keep target),(Keep(strlit "data")),(Keep(strlit "data_n")),KeptCode;
try solve[cbn[List.In];tauto];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz8d0.

Module Qz8d1.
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
Import Qz6a7 Qz6a8 Qz6a9 Qz64c Qz76.
Import Qz6aa Qz677 Qzd4.
Definition block_tail_writes (base a:word 64):=a<>(base+n2w 56)%w /\a<>(base+n2w 64)%w /\a<>(base+n2w 72)%w.
Lemma block_clear_effect {F}(s t:state 64 F) base off:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->evaluate(set_zero_field off,s)=(None,t) ->
globals t=globals s /\forall a,a<>(base+n2w off)%w ->memory t a=memory s a.
Proof.
intros G Run;destruct(store_keeps_bindings _ _ _ _ Run) as(_ & Gl);split;[exact Gl|].
assert(Addr:eval s(global_field(strlit "bs")(n2w off))=Some(ValWord(base+n2w off)%w)).
{ unfold global_field;cbn [eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_scalar s t _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) Addr eq_refl Run))).
Qed.
Theorem block_extra_result {F}(s t:state 64 F) base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->
aligned 3 hp ->sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_extra,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
records_in_order t base hp stop [account_index_table] /\
forall a,w2n a+8<=w2n hp ->block_tail_writes base a ->memory t a=memory s a.
Proof.
intros M G Hp Al Low Room Limit Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & W1 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(v & W2 & Last).
destruct(block_clear_effect s u base 56 G W1) as(G1 & F1).
destruct(block_clear_effect u v base 64 ltac:(rewrite G1;exact G) W2) as(G2 & F2).
assert(C:@record_tail_contract F(strlit "bs")80 [account_index_table](record_chain(strlit "bs")account_index_table journal_tail)).
{ apply record_chain_sound;[now right|vm_compute;reflexivity|intros r [<-|[]];vm_compute;discriminate|intros r []|apply journal_tail_checked]. }
destruct(C v t base hp ret (mapped_preserved _ _ _ _ W2 (mapped_preserved _ _ _ _ W1 M)) ltac:(rewrite G2,G1;exact G)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact Hp) Al Low Room Limit Last) as(stop & H & A & End & Result & Frame).
exists stop;split;[exact H|split;[exact A|split;[exact End|split;[exact Result|]]]].
intros a Bound (D1 & D2 & D3);rewrite(Frame a Bound),F2,F1;try assumption;[reflexivity|].
intros r [<-|[]];exact D3.
Qed.
End Qz8d1.

Module Qz8d2.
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
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677.
Import Qz6a4 Qzd4 Qz184.

Import Qz1c6 Qz8c Qz17c Qz6a2 Qz6a3.
Import Qz6a7.
Import Qz6a8.
Import Qz6a5 Qz6a6.
Lemma records_order_frame {F}(s t:state 64 F) base lo hi rows width (untouched:word 64->Prop):
records_in_order s base lo hi rows ->w2n base+width<=w2n lo ->
memaddrs t=memaddrs s ->
(forall r,List.In r rows ->record_offset r+8<=width /\untouched(base+n2w(record_offset r))%w) ->
(forall a,w2n base+width<=w2n a ->untouched a) ->
(forall a,w2n a+8<=w2n hi ->untouched a ->memory t a=memory s a) ->
records_in_order t base lo hi rows.
Proof.
intros Table;revert lo Table;induction rows as[|r rs IH];intros lo Table Begin Dom Fields High Frame;[exact Table|].
destruct Table as(tab & stop & L & (Slot & Bound & Empty) & R & Tail).
destruct(Fields r(or_introl eq_refl)) as(Offset & Safe).
pose proof(w2n_lt hi) as Lim.
exists tab,stop;split;[exact L|split;[|split;[exact R|apply(IH stop Tail ltac:(lia) Dom);[intros r' I;apply Fields;now right|exact High|exact Frame]]]].
split;[destruct Slot as(D & Read);split;[rewrite Dom;exact D|unfold gas_cell;rewrite Frame;[exact Read|rewrite frame_slot_offset by lia;lia|exact Safe]]|split;[exact Bound|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty ltac:(lia) Dom).
intros k K;unfold gas_cell;apply Frame;[rewrite frame_slot_offset by lia;lia|apply High;rewrite frame_slot_offset by lia;lia].
Qed.


Lemma record_lists_append {F}(s:state 64 F) base lo mid hi rows more:
w2n mid<=w2n hi ->records_in_order s base lo mid rows ->records_in_order s base mid hi more ->
records_in_order s base lo hi (rows++more).
Proof.
intros Grow;revert lo;induction rows as[|r rs IH];intros lo H T.
- change(w2n lo<=w2n mid) in H;cbn [app];destruct more as[|x xs];[cbn [records_in_order] in *;lia|].
destruct T as(tab & stop & A & Table & B & Tail);exists tab,stop;split;[lia|auto].
- destruct H as(tab & stop & L & Table & E & Tail);exists tab,stop;split;[exact L|split;[exact Table|split;[lia|exact(IH stop Tail T)]]].
Qed.
End Qz8d2.

Module Qz8d3.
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
Import Qz6a7 Qz6a8 Qz6a9 Qz64c Qz76.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Theorem block_record_tables {F}(s t:state 64 F) base hp ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord base) ->heap_ptr_at s hp ->aligned 3 hp ->
sourceBase<=w2n hp ->w2n base+80<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(block_state_fields,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\exists stop,heap_ptr_at t stop /\aligned 3 stop /\
w2n hp<=w2n stop<=w2n heap_limit /\records_in_order t base hp stop (block_rows++[account_index_table]).
Proof.
intros M G P Al Low B Limit Run.
split;[rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,s) (proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact G|].
rewrite block_initializer_shape in Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Store & Tail).
destruct(store_keeps_bindings _ _ _ _ Store) as(_ & Gu).
destruct(record_sequence_prefix (strlit "bs")80 block_rows block_extra u t base hp ret (or_intror eq_refl) block_rows_checked
(mapped_preserved _ _ _ _ Store M) ltac:(rewrite Gu;exact G) ltac:(unfold heap_ptr_at;rewrite Gu;exact P) Al Low B Limit Tail)
as(mid & after & (Ptr & A & Grow & Prefix & _) & Map & _ & Bind & Extra).
destruct(block_extra_result mid t base after ret Map Bind Ptr A ltac:(lia) ltac:(lia) ltac:(lia) Extra)
as(stop & Final & Aligned & End & Last & Same).
exists stop;split;[exact Final|split;[exact Aligned|split;[lia|]]].
apply(record_lists_append t base hp after stop block_rows [account_index_table] ltac:(lia));[|exact Last].
apply(records_order_frame mid t base hp after block_rows 80 (block_tail_writes base) Prefix B (proj1(evaluate_invariants _ _ _ _ Extra))).
- intros r In;pose proof(planned_offsets 80 block_rows block_rows_checked r In) as Width;split;[exact Width|].
assert(L:w2n base+80<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Small:record_offset r<=48) by(cbv [block_rows List.In] in In;repeat destruct In as[<-|In];try contradiction;vm_compute;discriminate).
unfold block_tail_writes;repeat split;intro E;apply(f_equal w2n) in E;rewrite !frame_slot_offset in E by lia;lia.
- intros a H;unfold block_tail_writes;repeat split;intro E;subst a;rewrite frame_slot_offset in H by(pose proof(w2n_lt hp);lia);lia.
- exact Same.
Qed.
End Qz8d3.

Module Qz8d4.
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
Import Qz2ac Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.
Definition block_allocation_mark(p:prog 64):=match p with
|Seq (panLang.Call(Some(Some(Global,k),None)) f _) _=>bool_decide(k=strlit "bs" /\ f=strlit "alloc")
|_=>false end.
Definition block_creation:=Seq(allocate_global_bytes(strlit "bs")80)block_state_fields.
Example block_factory_position:prefix_target block_allocation_mark [] (function_body guestFn_state_init)=Some block_creation.
Proof. reflexivity. Qed.
Theorem state_init_record_tables {F}(s t:state 64 F) ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base stop,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\sourceBase<=w2n base /\
heap_ptr_at t stop /\aligned 3 stop /\w2n base+80<=w2n stop<=w2n heap_limit /\
records_in_order t base (heap_next base(n2w 80)) stop (block_rows++[account_index_table]).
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
destruct(block_record_tables mid last base h ret (mapped_preserved _ _ _ _ Alloc Mu) B H Al ltac:(lia) Room High Init)
as(Binding & stop & Post & A & End & Tables).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole) as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z)) in All;rewrite Run in All;injection All as <-.
pose proof(f_equal fst Keep) as Mem;change(memory t=memory last) in Mem.
pose proof(f_equal snd Keep) as G2;change(globals t=globals last) in G2.
pose proof(mapped_preserved _ _ _ _ Run M) as Mt;pose proof(mapped_preserved _ _ _ _ Whole Mu) as Ml.
assert(Dom:memaddrs t=memaddrs last) by(rewrite(proj2 Mt),(proj2 Ml);reflexivity).
exists base,stop;split;[rewrite G2;exact Binding|split;[exact Low|split;[unfold heap_ptr_at;rewrite G2;exact Post|split;[exact A|split;[lia|]]]]].
apply(records_order_frame last t base h stop _ 80 (fun _=>True) Tables Room Dom).
- intros r Inside;split;[|exact Logic.I];apply in_app_or in Inside as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- intros;exact Logic.I.
- intros a _ _;rewrite Mem;reflexivity.
Qed.
End Qz8d4.

Module Qz8d5.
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
Definition block_mark_call:=Call(Some(None,None))(strlit "htab_set")(table_arguments block_reads).

Lemma returning_block_mark {F}(s t:state 64 F) owner tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists en fin v key,state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word s(strlit "addr")key /\has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),fin).
Proof.
intros C Bs Slot Run.
change(evaluate(Seq block_mark_call (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence block_mark_call _ _ _ _ eq_refl Run)as(u & Mark & Done).
rewrite evaluate_eqn in Done;injection Done as _ <-.
destruct(returning_local_call s u None _ _ Mark)as(p & ls & sh & v & fin & Enter & Body & Exit & _).
destruct(account_setter_entry s block_reads p ls sh C Enter)as(-> & h & actual & key & Fields & Addr).
set(en:=set_locals ls(dec_clock s))in *.
change(field_table_entry en block_reads h actual key)in Fields;pose proof Fields as(G & Dom & Cell & T & K & V).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord h))in G;rewrite Bs in G;injection G as <-.
change(gas_cell s owner 72=panSem.Word actual)in Cell;rewrite(proj2 Slot)in Cell;injection Cell as <-.
exists en,fin,v,key;exact(conj eq_refl(conj Exit(conj Addr(conj T(conj K(conj V Body)))))).
Qed.
Theorem empty_block_read_frame {F}(s t:state 64 F) owner tab frontier size stride ret:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->
empty_owned_table s frontier tab size stride no_segments ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\live_heap_table t frontier tab size stride /\
forall a,w2n frontier<=w2n a ->memory t a=memory s a.
Proof.
intros M Bs Slot Empty Run.
destruct(returning_block_mark s t owner tab ret (proj1 M) Bs Slot Run)as(en & fin & v & key & Entry & Exit & _ & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
change(empty_owned_table(state_frame s)frontier tab size stride no_segments)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *.
destruct(empty_table_set_ready en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap(Word(n2w 1))v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Body)as(Gl & Ready).
split;[change(globals(state_frame t)=globals s);rewrite Exit,<- (f_equal (@globals _ _) Entry:globals en=globals s);exact Gl|split].
- change(live_heap_table(state_frame t)frontier tab size stride);rewrite Exit.
exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact(singleton_ready_routed fin tab ks ns ord size stride cap ltac:(unfold cap;lia) Ready)|].
change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in *;repeat split;assumption||lia.
- intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Exit,<- (f_equal (@memory _ _) Entry:memory en=memory s).
exact(empty_setter_outside en fin tab(n2w 1)size stride ks ns ord(n2w 0)cap _ v Me T V Zero Head
ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Body a (or_intror (N.le_trans _ _ _ End Bound))).
Qed.
End Qz8d5.

Module Qz8d6.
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
Import Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.

Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1.
Import Qz874 Qz873 Qz5b6 Qz5ae Qz5ad Qz54b Qz5b0 Qz159 Qz189 Qz5b2 Qz5a4 Qz318 Qz8a9 Qz61c Qz81 Qz1af Qz55 Qz17a Qz473 Qz17b Qze3.
Import Parameters.
Definition setter_raises(p:prog 64):=match p with panLang.Raise tag _=>bool_decide(tag=strlit "EvmErr")|_=>false end.
Definition setter_members:=Eval vm_compute in grow_preparation 12 [strlit "htab_set"].
Definition setter_member f:=existsb(fun g=>bool_decide(f=g))setter_members.
Example setter_exception_check:forallb(excluded_entry setter_raises setter_member)(functions guestAst)=true /\
excludes_site setter_raises setter_member(function_body guestFn_htab_set)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma setter_completed_return {F}(s t:state 64 F) r:code s=guest_table ->
evaluate(function_body guestFn_htab_set,s)=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Run Fin;destruct r as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Fin;subst tag.
destruct(exception_origin (strlit "EvmErr") err _ _ Run)as(label & e & u & At & -> & _).
pose proof(excluded_reach _ _ (proj1 setter_exception_check) _ _ _ _ C (proj2 setter_exception_check) At)as Bad;discriminate Bad.
Qed.
End Qz8d6.

Module Qz8d7.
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
Definition local_tail (p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz8c4 Qz680 Qz682.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz8d5 Qz173.
Definition block_lookup_tail:=after_account_mark pre.
Definition after_block_read:=match block_lookup_tail with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
End Qz8d7.

Module Qz8d8.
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
Lemma block_read_keys name: name=strlit "ts" \/name=strlit "bs" ->
forallb(Qz17c.entry_ok name setter_member)(functions guestAst)=true /\
keeps_key name setter_member(function_body guestFn_record_pre_state_read)=true.
Proof. intros[->| ->];vm_compute;split;reflexivity. Qed.
Theorem owned_block_read_frame {F}(s t:state 64 F)owner tab heap key ret owns:
mapped s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->leaf_table_slot s owner 72 tab ->has_word s(strlit "addr")key ->
owned_heap_table s heap tab 20 24 (separated_segments owns tab 24) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,query_words key 20 a ->exists base bytes,owns base bytes /\contained_word base bytes a) ->
w2n key+20<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\owned_heap_table t stop tab 20 24 (separated_segments owns tab 24)) /\
(forall name,name=strlit "ts" \/name=strlit "bs" ->FLOOKUP(globals t)name=FLOOKUP(globals s)name) /\
forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a.
Proof.
intros M Bs Slot Key Owned Ranges Query Fit Hp Al Limit Tab Run.
destruct(returning_block_mark s t owner tab ret (proj1 M) Bs Slot Run)as(en & fin & v & actual & Entry & Exit & A & T & K & V & Body).
unfold has_word in Key,A;rewrite Key in A;injection A as <-.
assert(Start:mapped en /\heap_ptr_at en heap /\owned_heap_table en heap tab 20 24 (separated_segments owns tab 24)).
{ change(mapped(state_frame en) /\heap_ptr_at(state_frame en)heap /\owned_heap_table(state_frame en)heap tab 20 24 (separated_segments owns tab 24));rewrite Entry;auto. }
destruct Start as(Me & H & In).
destruct(insert_around_segments en fin tab heap key (n2w 1)v 20 24 3 owns In Ranges Query Fit H Al Limit Tab ltac:(unfold table_key_width;lia) eq_refl Me T K V Body)as(Post & Keep).
split.
- destruct Post as(stop & Ptr & Align & Growth & Table);exists stop;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Ptr|split;[exact Align|split;[exact Growth|change(owned_heap_table(state_frame t)stop tab 20 24 (separated_segments owns tab 24));rewrite Exit;exact Table]]].
- split.
+ intros name N;destruct(block_read_keys name N)as(Closed & Safe);exact(run_keeps_key name setter_member Closed (function_body guestFn_record_pre_state_read,s) (proj1 M) Safe _ _ Run).
+ intros b n a Seg Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Keep b n a Seg Cell).
Qed.

Lemma protected_transaction_row {F}(s t:state 64 F)owner tab stop row (heap:word 64) (owns:word 64 ->N ->Prop):
memaddrs t=memaddrs s -> stored_record_table s owner tab stop row ->record_offset row+8<=72 ->
owns owner 72 ->owns tab 88 ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a) ->
stored_record_table t owner tab stop row.
Proof.
intros Dom (Slot & Fit & Empty) Small Own Header Ranges Keep.
destruct(Ranges _ _ Own)as(_ & _ & Bound);destruct(Ranges _ _ Header)as(_ & _ & BoundTab).
split;[split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite(Keep owner 72 _ Own);[exact(proj2 Slot)|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia]]|split;[exact Fit|]].
apply(empty_header_transport s t stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Sm;unfold gas_cell;apply(Keep tab 88 _ Header);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qz8d8.

Module Qz8d9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Section Target.
Variable ptr:word 64.
Variable pos:N.
Hypothesis Pos:pos+8<=176.
Definition target_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\ has_word s(strlit "target")ptr /\
(paid=true ->gas_cell s msg pos=panSem.Word ptr).
Definition target_phase {F} paid ds p:=forall(s last:state 64 F) msg,target_fact paid s msg ->
follows_route ds p s system_route last ->target_fact true last msg.
Definition target_effect {F} paid next p:=forall(s t:state 64 F) msg,target_fact paid s msg ->evaluate(p,s)=(None,t) ->target_fact next t msg.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg pos=panSem.Word ptr) ->target_fact next t msg.
Proof.
intros(Map & M & Region & Target & _) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|split;[unfold has_word;rewrite L;exact Target|exact Keep]]]].
Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply target_written;[exact H|exact W|discriminate]. Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w pos))(Var Local(strlit "target"))).
Proof.
intros s t msg H W;eapply target_written;[exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "target"))=Some(ValWord ptr)) W))).
Qed.
Lemma later_target_store {F} off e:pos<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply target_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma target_end {F}:@target_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>function_body guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Target & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w pos)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Target]|].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

End Target.
Ltac install_target_field :=

repeat first [apply target_end|
eapply target_sequence;[discriminate|first[apply target_write|apply before_target_store|apply later_target_store;first[split;reflexivity|apply N.leb_le;reflexivity]|apply target_skip]|]|
eapply target_table;[apply N.leb_le;reflexivity|discriminate|discriminate|discriminate| ]] .

Lemma installed_operand_fields {F} ptr : @target_phase ptr 24 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
Lemma installed_code_fields {F} ptr : @target_phase ptr 104 F false system_field_steps system_fields.
Proof. install_target_field. Qed.
End Qz8d9.

Module Qz8da.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz8d9.
Section Target.
Variable ptr:word 64.
Definition target_fact {F}:= @Qz8d9.target_fact ptr 24 F.
Definition target_phase {F}:= @Qz8d9.target_phase ptr 24 F.
Definition target_effect {F}:= @Qz8d9.target_effect ptr 24 F.
Lemma target_sequence {F} paid next a b ds:a<>b ->@target_effect F paid next a ->
@target_phase F next ds b ->@target_phase F paid (seq_second::ds)(Seq a b).
Proof. apply Qz8d9.target_sequence;try (apply N.leb_le;reflexivity). Qed.
Lemma target_written {F} paid next s t msg off rhs:
target_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 24=panSem.Word ptr) ->target_fact next t msg.
Proof. apply Qz8d9.target_written;try (apply N.leb_le;reflexivity). Qed.
Lemma before_target_store {F} off rhs:@target_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. apply Qz8d9.before_target_store;try (apply N.leb_le;reflexivity). Qed.
Lemma target_write {F}:@target_effect F false true(Store(increment(strlit "m")(n2w 24))(Var Local(strlit "target"))).
Proof. apply Qz8d9.target_write;try (apply N.leb_le;reflexivity). Qed.
Lemma later_target_store {F} off e:24<off<176 ->@target_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof. apply Qz8d9.later_target_store;try (apply N.leb_le;reflexivity). Qed.
Lemma target_skip {F}:@target_effect F true true panLang.Skip.
Proof. apply Qz8d9.target_skip;try (apply N.leb_le;reflexivity). Qed.
Lemma target_end {F}:@target_phase F true [] system_route.
Proof. apply Qz8d9.target_end;try (apply N.leb_le;reflexivity). Qed.
Lemma target_table {F} key args b ds:key<>strlit "m" ->key<>strlit "target" ->b<>function_body guestFn_htab_new ->
@target_phase F true ds b ->@target_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof. apply Qz8d9.target_table;try (apply N.leb_le;reflexivity). Qed.

Lemma installed_target_fields {F}:@target_phase F false system_field_steps system_fields.
Proof. apply Qz8d9.installed_operand_fields. Qed.
End Target.
End Qz8da.

Module Qz8db.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import Qz17c Qz319 Qz8b9 Qz8bc Qz5bd Qz3 Qz5 Qz1e Qz18 Qz81 Qz318 Qz5be Qz3ae Qz2f0 Qz3ac Qz3ad Qz333 Qz2db Qz31e Qz31b Qz2f1 ProtectedGlobal Qz4f Qz3ab.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Example sys_heap_checks:
forallb(excluded_entry system_body_marker Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine post_fork=true /\check_marks [] post_fork=true /\writes_other_heap post_fork=true /\
forallb(fun k=>keeps_key k after_fork_routine post_fork)system_target_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem system_static_target {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start sys s ->
List.In key system_target_globals ->allocated_target key s.
Proof.
intros M B At Member;destruct(system_after_fork start s (proj1 M) At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(returned_fork_target start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct sys_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C ((proj1(forallb_forall _ _))All key Member) Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(runtime_heap_floor post_fork last (w2n ptr+24) C _ system_body_marker Table Marks Pure _ _ _ Post (proj2(proj2(proj2 before_system_fork)))).
+ intros p u args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(allocated_through(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End Qz8db.

Module Qz8dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Import Qz8d9.
Local Lemma installed_recipient_field {F} ptr : @Qz8d9.target_phase ptr 32 F false Qz4a8.system_field_steps Qz4a8.system_fields.
Proof. Qz8d9.install_target_field. Qed.
Theorem system_message_recipient {F}(start last:state 64 F) msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists ptr,has_word last(strlit "target")ptr /\sourceBase<=w2n ptr /\allocated_region last msg /\gas_cell last msg 24=panSem.Word ptr /\gas_cell last msg 32=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(system_target_origin start sys ptr C Root Target)as(key & Member & Actual).
destruct(system_static_target start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qz8d9.target_fact ptr 24 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
assert(Fact32:Qz8d9.target_fact ptr 32 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_recipient_field ptr entry last m Fact32 Rest)as(_ & _ & _ & _ & Rec).
destruct(Qz8d9.installed_operand_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;exact(conj Last(conj Low(conj R(conj(Cell eq_refl)(Rec eq_refl))))).
Qed.
End Qz8dc.

Module Qz8dd.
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
Definition code_row_at {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\stored_record_table s owner tab stop code_row.




Definition older_empty_block {F}(s:state 64 F)(owner tab:word 64):=exists bs block frontier,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\leaf_table_slot s bs 72 block /\empty_owned_table s frontier block 20 24 no_segments /\
w2n frontier<=w2n(owner+n2w 40)%w /\w2n frontier<=w2n tab.
Lemma code_row_after_empty_read {F}(s t:state 64 F)owner tab stop ret:
mapped s ->code_row_at s owner tab stop ->older_empty_block s owner tab ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->code_row_at t owner tab stop.
Proof.
intros M (Ts & (Dom & Handle) & Fit & Table) (bs & block & frontier & Bs & Slot & Empty & Lower & Before) Run.
destruct(empty_block_read_frame s t bs block frontier 20 24 ret M Bs Slot Empty Run)as(Gl & Live & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Same.
split;[rewrite Gl;exact Ts|split;[split;[rewrite Same;exact Dom|unfold gas_cell;rewrite Keep by exact Lower;exact Handle]|split;[exact Fit|]]].
apply(empty_header_transport s t stop stop tab _ _ _ Table (N.le_refl _) Same);intros off Sm;unfold gas_cell;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia].
Qed.
Import Qz8dc Qze1 Qz4f9 Qz31b Qz330 Qz5d5 Qz321.
End Qz8dd.

Module Qz8de.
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


Definition older_words {F}(s t:state 64 F)(base:word 64):=forall a,88<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a.
End Qz8de.

Module Qz8df.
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
Import Qz7c1 Qz8d4.
Example block_record_floor_checks:
forallb(excluded_entry block_allocation_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry block_allocation_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_block_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark early_calls a=true ->block_allocation_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 block_record_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem block_record_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
block_allocation_mark p=true ->reached Qz1e.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_block_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_block_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_block_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ block_allocation_mark (proj2 block_record_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz8df.

Module Qz8e0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Section Environment.
Variable ptr slot:word 64.
Variable contents:panSem.word_lab 64.
Definition environment_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\ has_word s(strlit "te")ptr /\
(paid=true ->gas_cell s msg 8=panSem.Word ptr) /\w2n slot<w2n msg /\memory s slot=contents.
Definition environment_phase {F} paid ds p:=forall(s last:state 64 F) msg,environment_fact paid s msg ->
follows_route ds p s system_route last ->environment_fact true last msg.
Definition environment_effect {F} paid next p:=forall(s t:state 64 F) msg,environment_fact paid s msg ->evaluate(p,s)=(None,t) ->environment_fact next t msg.
Lemma environment_sequence {F} paid next a b ds:a<>b ->@environment_effect F paid next a ->
@environment_phase F next ds b ->@environment_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma environment_written {F} paid next s t msg off rhs:
off<176 ->environment_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 8=panSem.Word ptr) ->environment_fact next t msg.
Proof.
intros Off (Map & M & Region & Environment & _ & Small & Old) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|split;[unfold has_word;rewrite L;exact Environment|split;[exact Keep|split;[exact Small|]]]]]].
destruct Region as(hp & fp & sp & P & Ord & Top);rewrite <-Old;apply(store_above s t _ _ (msg+n2w off)%w(w2n msg) Map (increment_eval s _ msg(n2w off)M) ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia) W slot Small).
Qed.
Lemma before_environment_store {F} off rhs:off<176 ->@environment_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros Off s t msg H W;eapply environment_written;[exact Off|exact H|exact W|discriminate]. Qed.
Lemma environment_write {F}:@environment_effect F false true(Store(increment(strlit "m")(n2w 8))(Var Local(strlit "te"))).
Proof.
intros s t msg H W;eapply environment_written with(off:=8);[lia|exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (proj1(proj2(proj2(proj2 H))) : eval s(Var Local(strlit "te"))=Some(ValWord ptr)) W))).
Qed.
Lemma later_environment_store {F} off e:8<off<176 ->@environment_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply environment_written with(off:=off);[lia|exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & _ & Gas & _).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma environment_skip {F}:@environment_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma environment_end {F}:@environment_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma environment_table {F} key args b ds:key<>strlit "m" ->key<>strlit "te" ->b<>function_body guestFn_htab_new ->
@environment_phase F true ds b ->@environment_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Nt Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Environment & Paid & Small & Old) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 8)%w L Map B)) as Frame;
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ slot L Map B))as SlotFrame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
destruct(SlotFrame _ _ _ Ptr Ord ltac:(lia))as(_ & _ & _ & _ & Kept).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Environment]|].
split;[|split;[exact Small|cbn[set_var set_locals memory];rewrite Kept;exact Old]].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.

Lemma installed_environment_fields {F}:@environment_phase F false system_field_steps system_fields.
Proof.
repeat first [exact environment_end|
eapply environment_sequence;[discriminate|first[apply environment_write|apply before_environment_store;reflexivity|apply later_environment_store;split;reflexivity|apply environment_skip]|]|
apply environment_table;[discriminate|discriminate|discriminate|]].
Qed.
End Environment.
End Qz8e0.

Module Qz8e1.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qza1 Qz1c0 Qz1c1 Qza0.
Lemma branch_clear_words {F} (s z:state 64 F) base pc ls sh value :
code s=guest_table ->lookup_code (code s)(strlit "memzero")[ValWord base;ValWord(n2w 176)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+176<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 22.
Proof.
intros C L A room clear;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
intros j J;refine(zeroed_word_range 176 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A room clear j J).
all:unfold has_word;change (locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 176)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem new_branch_fields {F} (s t:state 64 F) base value :
code s=guest_table -> FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit -> aligned 3 base ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return value),t) ->
memory t base=panSem.Word(n2w 3) /\forall j,0<j<22 ->memory t(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C H safe aligned_base E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & ptr & u & v & args & L & init & fields & ->).
cbn [extra.OPT_MMAP eval] in args;injection args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate].
pose proof (evaluate_code_invariant _ _ _ _ init) as Cu.
apply (heap_alloc_return _ _ (n2w 176) _) in init;[|exact C|unfold has_word;change (FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 176:word 64))) (strlit "n")=Some(ValWord(n2w 176)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as (p & start & reserve & ceiling & -> & mem & glob);change (FLOOKUP (globals s) (strlit "heap_ptr")=Some(ValWord p)) in start;rewrite H in start;injection start as <-.
pose proof (reserve safe) as size_bound;change (w2n(n2w 176:word 64)) with 176 in size_bound.
assert (room:w2n base+176<=dimword 64) by (pose proof (w2n_lt heap_limit);lia).
set (nd:=set_var _ _ _) in fields;destruct (call_then_return _ _ _ _ _ _ fields) as (vs & pc & ls & sh & ret & z & args & L & clear & tail).
cbn [extra.OPT_MMAP eval] in args;unfold nd in args;cbn [set_var set_locals locals] in args;rewrite FLOOKUP_UPDATE in args;injection args as <-.
assert (Cn:code nd=guest_table) by (unfold nd;cbn [set_var set_locals code];rewrite Cu;exact C).
pose proof(branch_clear_words nd z base pc ls sh ret Cn L aligned_base room clear) as Zero.
set(after:=set_locals(locals nd)z) in tail.
assert(W:has_word after(strlit "nd")base) by(unfold has_word,after,nd;cbn [set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(fs:=[(n2w 0:word64,field_literal(n2w 3))]).
assert(V:forall off f,In(off,f)fs ->exists v,field_value after f=Some(Val v)) by(intros off f [Pair|[]];injection Pair as E1 E2;subst off f;eexists;reflexivity).
pose proof(constructor_word_sound (strlit "nd")fs after v base value W V tail) as Read.
cbn [fs constructor_word field_value] in Read;rewrite (proj1 WORD_ADD_0) in Read.
split.
- specialize(Read base);destruct(decide(base=base));[now injection Read|contradiction].
- intros j J;specialize(Read(base+n2w(8*j))%w);destruct(decide _) as [Eq|Ne].
+ apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
+ change(memory after(base+n2w(8*j))%w) with(memory z(base+n2w(8*j))%w) in Read;rewrite(Zero j ltac:(lia)) in Read;now injection Read.
Qed.
End Qz8e1.

Module Qz8e2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qzf5 Qzd0.
Import Qz51 Qz159 Qz3bb Qz3bc Qz4d Qz50 Qza1 Qz4f.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz8e1 Qz1c1 Qz1c0.
Theorem fresh_message_words {F}(s t:state 64 F) m ret:
code s=guest_table ->heap_ptr_at s m ->aligned 3 m ->w2n m+176<=dimword 64 ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\zero_words_before t m 22.
Proof.
intros C Hp Al Room E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(base & At & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")base) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
split;[reflexivity|].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
exact(branch_clear_words entry z m p ls2 rt2 val Ce L2 Al Room Clear).
Qed.
End Qz8e2.

Module Qz8e3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a8.
Import Qz4b7.
Definition system_scalar_rhs:list(exp 64):=[
Var Global(strlit "be");Var Local(strlit "te");Var Global(strlit "vm_system_address");
Var Local(strlit "target");Var Local(strlit "data");Var Local(strlit "data_n");
RField 0 (Var Local(strlit "code"));RField 1 (Var Local(strlit "code"));
Const(n2w 30000000);Panop Mul [Const(n2w 97920);Const(n2w 16)]].
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Definition scalar_inputs:=forall (s:state 64 F),locals s=locals entry ->globals s=globals entry ->
forall e,List.In e system_scalar_rhs ->forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=1.
Definition flag_fact (early:bool)(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
gas_cell s msg 136=gas_cell entry msg 136 /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition flag_phase early ds p:=forall s last,flag_fact early s ->follows_route ds p s system_route last ->gas_cell last msg 136=gas_cell entry msg 136.
Lemma flag_store early off e ds b:
(early=true /\ off+8<=136 /\List.In e system_scalar_rhs \/136<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs ->
flag_phase early ds b ->flag_phase early (seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last (Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply mapped_preserved;eassumption|split;[unfold has_word;now rewrite L|split;[eapply region_globals;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold gas_cell.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(bounded_store_effect _ _ s u None _ 8 (increment_eval s _ msg(n2w off) M)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia) Run)as(_ & Keep).
apply Keep;right;rewrite !frame_slot_offset by lia;lia.
+ apply(store_above s u _ _ (msg+n2w off)%w(w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) Run);rewrite frame_slot_offset by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma flag_table early key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
flag_phase false ds b ->flag_phase early (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last (Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 136)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold gas_cell;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma flag_skip early ds b:Skip<>b ->flag_phase early ds b ->flag_phase early (seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem constructed_flag_footprint:scalar_inputs ->flag_phase true system_field_steps system_fields.
Proof.
intro Width;repeat first [apply flag_store;[first[right;split;reflexivity|left;split;[reflexivity|split;[apply N.leb_le;reflexivity|cbn[system_scalar_rhs List.In];tauto]]]|discriminate|exact Width|]|
apply flag_table;[discriminate|discriminate|]|apply flag_skip;[discriminate|]].
intros s last (_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem system_flag_after_fields {F}(entry last:state 64 F) msg te target data len be sender c n:
mapped entry ->has_word entry(strlit "m")msg ->allocated_region entry msg ->
has_word entry(strlit "te")te ->has_word entry(strlit "target")target ->
has_word entry(strlit "data")data ->has_word entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry system_route last ->
gas_cell last msg 136=gas_cell entry msg 136.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(constructed_flag_footprint entry msg _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold has_word in *;cbn[system_scalar_rhs List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
End Qz8e3.

Module Qz8e4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Import Qz159 Qz8cf Qz8e0 Qz770 Qz3de Qz450 Qz23.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz8e2.
Lemma fresh_flag_region {F}(s t:state 64 F) ret:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\allocated_region t m /\gas_cell t m 136=panSem.Word(n2w 0).
Proof.
intros C Arena Run;destruct(constructed_region s t ret C Arena Run)as(m & -> & R).
destruct(new_message_heap_prefix s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(fresh_message_words s t hp _ C H ltac:(unfold ordered_arenas in Ord;tauto) Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero 17 eq_refl)]].
Qed.
End Qz8e4.

Module Qz8e5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzf5 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz31b Qz4a8 Qz8da Qz8be Qz8db Qz8bc Qz8cc Qz4f9 Qz8ae Qz5d5 Qz330 Qz776 Qze3 Qz2ac Qz4ff.
Import Qz159 Qz8cf Qz8e0 Qz770 Qz3de Qz450 Qz23.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz8e2 Qz8e3 Qz8d0 Qz8e4.
Local Abbreviation fields:=Qz4a8.system_fields.
Local Abbreviation steps:=Qz4a8.system_field_steps.
Example message_flag_route:unique_route steps system_route_mark fields system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_system_transfer_flag input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start system_route last ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->gas_cell last msg 136=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(reached_constructor_inputs _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached Qz1e.entry_call start fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,global_word s0 key ->global_word u key).
{ intros key H;apply(reached_global_word _ _ _ _ _ Ru);exact H. }
assert(Be:global_word u(strlit "be"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:global_word u(strlit "vm_system_address"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_flag_region st _ _ (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
rewrite(system_flag_after_fields entry last m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Qz8e5.

Module Qz8e6.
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


Example system_entry_after_state_init:
forallb(cut_entry tail_marker system_body_marker safe_before_init)(functions guestAst)=true /\
before_cut tail_marker system_body_marker safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker system_body_marker safe_before_init(function_body guestFn_process_unchecked_system_transaction)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem initialized_tail_storage_key {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start initialized_attempt_tail st ->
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(returned_initializer_key_floor start _ last v M Base E Run)as(buf & Key & Floor).
exists buf;auto.
Qed.



Import Qz4a8 Qz8e5 Qz770 Qz1da Qz3b7 Qz4f9 Qz54 Qz8b2.
End Qz8e6.

Module Qz8e7.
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
Definition mpt_first_allocations:=[(strlit "empty_trie_root",32);(strlit "empty_code_hash",32);(strlit "mpt_nib_scratch",64)].
Definition mpt_after_allocations:=match function_body guestFn_mpt_init with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ p))))=>p|_=>panLang.Skip end.
Definition mpt_hash_allocation:=allocate_global_bytes(strlit "mpt_hash_scratch")40.
Definition mpt_key_allocation:=allocate_global_bytes(strlit "mpt_key_scratch")16.
Example mpt_init_phrases:function_body guestFn_mpt_init=allocation_prefix mpt_first_allocations(Seq mpt_hash_allocation(Seq mpt_key_allocation mpt_after_allocations)).
Proof. reflexivity. Qed.
Theorem mpt_initializer_scratch {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out last,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\heap_ptr_at t last /\
w2n hp<=w2n out /\w2n out+40<=w2n last<=w2n heap_limit.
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
exists out,(heap_next after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold heap_ptr_at;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qz8e7.

Module Qz8e8.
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
Definition mpt_start:=discard "mpt_init" [].
Definition after_mpt_startup:=match after_sponge_startup with Seq _ (Seq _ p)=>p|_=>panLang.Skip end.
Definition after_mpt_calls(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "mpt_init")).
Definition no_main_calls(f:funname):=negb(bool_decide(f=strlit "main")).
Definition calls_mem_init(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init")|_=>false end.
Example mpt_scratch_checks:
List.forallb(entry_ok(strlit "mpt_hash_scratch")after_mpt_calls)(functions guestAst)=true /\
keeps_key(strlit "mpt_hash_scratch")after_mpt_calls after_mpt_startup=true /\
List.forallb(excluded_entry calls_mem_init no_main_calls)(functions guestAst)=true /\
excludes_site calls_mem_init no_main_calls after_mpt_startup=true /\
check_marks [] after_mpt_startup=true /\writes_other_heap after_mpt_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem runtime_mpt_scratch {F}(s t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(mpt_start,s)=(None,t) ->
exists out,w2n hp<=w2n out /\forall observer,
List.forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
forall p u,reached after_mpt_startup t p u ->observer p=true ->
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\allocated_through(w2n out+40)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) C) as Ct.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
destruct(mpt_initializer_scratch (set_locals ls(dec_clock s)) z hp val C Ptr Hi Eval) as(out & last & Out & Last & Lo & End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_scratch_checks as(Closed & Safe & Ex & Pure & Marks & Writes).
split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(runtime_heap_floor after_mpt_startup _ (w2n out+40) Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ct Pure Visit) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End Qz8e8.

Module Qz8e9.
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
Import Qz8e7 Qz8e8 ProtectedGlobal Qz17c Qz318 Qz3ad Qz3ae Qz5bf Qz3ab Qz333 Qz3ac.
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
End Qz8e9.

Module Qz8ea.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Import Qz87a.
Import alignment.
Import Qz87f Qz4f Qz159 Qz694.
Import Qz880.
Import Qz19a Qz76 Qz63 Qz335 Qz5ba Qz3ab Qz334 Qz2b5 Qzb.
Import Qz881.
Import Qz882 Qz77f Qz7c5 Qz44a Qz318.
Import Qz883 Qz889 Qz8f Qz7 Qz88d Qz1e.
Import Qz88f Qze6 Qz42 Qz55 Qz54 Qz56.
Definition header_binding:=database_call_site(strlit "hdr").
End Qz8ea.

Module Qz8eb.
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
Import Qz8ea Qz8de Qz42 Qz4a6 Qz56 Qz87a Qze6 Qz883 Qz8b9 Qz54 Qz55 Qz88f Qz2f0 Qz26 Qze1.
Local Abbreviation system_body:=(function_body guestFn_process_unchecked_system_transaction).
End Qz8eb.

Module Qz8ec.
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
Example initialized_block_key_frame:keeps_key(strlit "bs")after_init_name block_state_fields=true.
Proof. vm_compute;reflexivity. Qed.
Theorem state_init_after_sponge {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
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
End Qz8ec.

Module Qz8ed.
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
Import Qz6a7 Qz6a8 Qz6a9 Qz64c Qz76.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz41a Qz877 Qz6ac Qz3ad.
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
End Qz8ed.

Module Qz8ee.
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
Import Qz2ac Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.
Import Qz8d4 Qz8ed Qz6ac Qz8ec.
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
End Qz8ee.

Module Qz8ef.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz159.
Import alignment.
Import Qz86 Qz16a Qz50a Qz50f Qz334.
Import Qz5b8 Qz5b9.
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
End Qz8ef.

Module Qz8f0.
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
Import Qz3 Qz1 Qz8c Qz14a Qz14e Qz150 Qz151 Qz152 Qz50 Qz51 Qzd4.
Open Scope N_scope.
Import Qz154 Qz4f Qz67 Qz40 Qz5 Qz68 Qz153.
Local Opaque evaluate guest_table.
Import Qz159.
Import Qz9e Qz4d.
Import Qz50b Qz50a.
Import Qz5b8 Qz15a Qz8ef Qz5b9.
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
End Qz8f0.

Module Qz8f1.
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
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz8c Qz1c6 Qz6a5 Qz6a6 Qz6a4 Qz8f0 Qz6a7 Qz6a8 Qz6a9.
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
End Qz8f1.

Module Qz8f2.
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
Import Qz2ac Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.
Import Qz8d4 Qz8ed Qz6ac Qz8ec.
Import Qz8f1.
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
End Qz8f2.

Module Qz8f3.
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
Import Qz8ee Qz8f2.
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
reached Qz1e.entry_call start initialized_attempt_tail st ->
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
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

Import Qz8ea Qz32a Qz876 Qz8e6 Qz32b.
End Qz8f3.

Module Qz8f4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qz362 Qz1c6 Qz1c4 Qz1c2 Qze7 Qze0 Qz173 Qze6 Qzf7 Qz3 Qze3 Qz81 Qz5 Qzd4 Qze4 Qz1.
Open Scope N_scope.
Local Opaque guest_table.
Definition constructor_tail:=match find_binding(strlit "hdr") attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qz8f4.

Module Qz8f5.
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
Definition outside_system f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(excluded_entry system_body_marker outside_system)(functions guestAst)=true /\excludes_site system_body_marker outside_system payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz8f5.

Module Qz8f6.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qz42 Qzd4 Qz51 Qz7d1 Qzf7.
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
End Qz8f6.

Module Qz8f7.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qzd4 Qz51 Qz7d1 Qzf7.
Import Qze7 Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz3bc Qze6 Qz42.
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
End Qz8f7.

Module Qz8f8.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qz42 Qzd4 Qz51 Qz7d1 Qzf7.
Import Qze7 Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Definition ommers_hash:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq ommers_hash after_ommers_hash.
Proof. reflexivity. Qed.
End Qz8f8.

Module Qz8f9.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qz42 Qzd4 Qz51 Qz7d1 Qzf7.
Import Qz41a Qz7 Qz1f7 Qz4f Qz800 Qz23 Qz7e0 Qz67 Qz4d.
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
End Qz8f9.

Module Qz8fa.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qzd4 Qz51 Qz7d1 Qzf7.
Import Qze7 Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz3bc Qze6 Qz42.

Import Qz8f7.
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
End Qz8fa.

Module Qz8fb.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz159 Qz4f Qz3ab Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qz42 Qzd4 Qz51 Qz7d1 Qzf7.
Import Qze7 Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz8f8.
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
End Qz8fb.

Module Qz8fc.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2 Qz17c.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qz42 Qzd4 Qz51 Qz7d1 Qzf7.
Import Qze7 Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz8f7 Qz8f8 Qz8f9 Qz1c5 Qz159 Qz4f Qz3ab.
Definition header_alloc_tail:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]header_record_fields.
Definition header_raw_decl:=Dec(strlit "raw")One(header_load(strlit "pl")0)header_alloc_tail.
Definition header_tmp_alloc:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq byte_command byte_tail).
End Qz8fc.

Module Qz8fd.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qz150 Qz170 Qze3 Qz8c Qz42 Qzd4 Qz51 Qz7d1 Qzf7.
Import Qze7 Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz8f7 Qz8f8 Qz8f9 Qz1c5 Qz159 Qz4f Qz3ab.
Import Qz8fa Qz8fb Qz8fc Qz8f3 Qz44f Qz6ad Qz8eb Qz17c Qz2ac.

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
End Qz8fd.

Module Qz8fe.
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
Import Qz7c1 Qz8d4.

Import Qz8f6 Qz362 Qz170.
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
End Qz8fe.

Module Qz8ff.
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
reached Qz1e.entry_call s payload_header_body u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
End Qz8ff.
