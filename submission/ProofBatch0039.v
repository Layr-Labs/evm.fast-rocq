From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0024 ProofBatch0029 ProofBatch0025 ProofBatch0038 ProofBatch0028 ProofBatch0006 ProofBatch0021 ProofBatch0002 ProofBatch0014 ProofBatch0011 ProofBatch0023 ProofBatch0003 ProofBatch0036 ProofBatch0005 ProofBatch0027 ProofBatch0012 ProofBatch0032 ProofBatch0010 ProofBatch0037 ProofBatch0022 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0001 ProofBatch0031 ProofBatch0034 ProofBatch0030 ProofBatch0035 ProofBatch0013 ProofBatch0019 ProofBatch0020 ProofBatch0015 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz600.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5ff Qz3ad Qz31b Qz4f Qze3.
Lemma observed_output_floor {F} observer tail (caller s:state 64 F) p low:
(forallb(excluded_entry observer Qz3ad.writer_family)(functions guestAst)=true) ->
code caller=guest_table ->output_tail_floor_check tail=true ->
pointer_property(above_floor low)caller ->reached tail caller p s ->
observer p=true ->pointer_property(above_floor low)s.
Proof.
intros Table C Q Init At Observe;unfold output_tail_floor_check in Q.
apply Bool.andb_true_iff in Q as [Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(runtime_heap_floor tail caller low C _ observer
Table Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(excluded_reach _ _ (proj1(proj2 output_floor_checks)) _ _ _ _ C NoInit Site) as Absent.
destruct sub;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.


Definition incorporation_factory (p:prog 64):bool:=match p with
|DecCall key One f [Const _] _=>bool_decide(f=strlit "alloc") &&
(bool_decide(key=strlit "t") || bool_decide(key=strlit "l") || bool_decide(key=strlit "nd"))
|_=>false end.
Example factory_excludes_heap_primitives:
forallb(excluded_entry incorporation_factory Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz600.

Module Qz601.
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
Import Qz5bc Qz5f3 Qz73.
Definition warm_index:=strlit "i".
Definition precompile_key:=Op asm.Add[Var Global precompile_global;Panop Mul[Var Local warm_index;Const(n2w 20)]]:exp 64.
Definition bump_index:=Assign Local warm_index (increment warm_index (n2w 1)):prog 64.
Definition warm_iteration:=Seq(warm_key precompile_key)bump_index.
Definition warm_guard:=Cmp Less(Var Local warm_index)(Const(n2w 18)):exp 64.
Definition warm_loop:=While warm_guard warm_iteration.
Definition after_precompiles:=match start_warming with Seq _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
End Qz601.

Module Qz602.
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
Section Observer.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe writer_family)(functions guestAst)=true.
Theorem generic_heap_observer:heap_in_range start ->writes_other_heap root=true ->
forall p s,reached root start p s ->observe p=true ->lower<=clock s ->heap_in_range s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:(writes_other_heap p=true /\(lower<=clock s ->heap_in_range s)) \/(excludes_site observe writer_family p=true)).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(ordinary_child root start lower Code Base Releases _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observe writer_family Table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step observe writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observe writer_family Table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Observer.
Definition output_allocation_site (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example output_allocation_exclusion:forallb(excluded_entry output_allocation_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_init_exclusion:forallb(excluded_entry output_allocation_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_output_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
output_allocation_site p=true ->reached Qz1e.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach output_allocation_site init_only output_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel output_allocation_site output_allocation_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Import SourceSemantics.
Import Qzf7 Qzd4 Qze3.
Import HostMemory.
Local Transparent guest_table.
Local Opaque guestAst evaluate.
End Qz602.

Module Qz603.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz41a Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Definition fork_code:=function_body guestFn_fork_init.
Definition fork_prefix:=fst(split_sequence 2 fork_code).
Definition array_install:=Call(Some(Some(Global,precompile_global),None))(strlit "alloc")[Panop Mul[Const(n2w 18);Const(n2w 20)]]:prog 64.
Definition fork_suffix:=snd(split_sequence 3 fork_code).
Definition fork_floor_env:=fold_left add_arena_routine (map strlit ["bswap64";"st_be32";"st_be64";"addr_from_words"]) fill_credit_table.
Lemma fork_floor_sound {F} low:@credit_env(allocated_through low) F fork_floor_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (helper_heap_floor low)). Qed.
Example fork_effects:arena_check fork_floor_env fork_prefix=true /\arena_check fork_floor_env fork_suffix=true /\keeps_key precompile_global after_fork_routine fork_suffix=true /\falls_through fork_prefix=true /\snd(split_sequence 2 fork_code)=Seq array_install fork_suffix.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition precompiles_allocated {F}(s:state 64 F):=exists base,FLOOKUP(globals s)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360)(globals s).
Theorem fork_allocates_precompiles {F}(s t:state 64 F) ret:mapped s ->allocated_through 0(globals s) ->
evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->precompiles_allocated t.
Proof.
intros M Floor Run;rewrite(split_sequence_evaluate 2 fork_code s) in Run;change(evaluate(Seq fork_prefix(snd(split_sequence 2 fork_code)),s)=(Some(panSem.Return ret),t)) in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(returning_sequence _ _ _ _ _ Flow Run) as(u & Before & Rest).
destruct(returning_sequence array_install fork_suffix u t ret eq_refl Rest) as(v & Alloc & Tail).
destruct(credit_check_sound _ (unrelated_heap_floor 0) _ (fork_floor_sound 0) _ P s u None M Floor Before Logic.I) as(base & Hp & _ & Limit).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Before M).
assert(A:evaluate(allocate_global_bytes precompile_global 360,u)=(None,v)).
{ rewrite evaluate_eqn in Alloc|-*;exact Alloc. }
destruct(allocate_global_layout u v precompile_global 360 base (proj1 Mu) Hp Limit ltac:(reflexivity) A) as(Room & End & _ & G).
assert(Ptr:FLOOKUP(globals v)precompile_global=Some(ValWord base)) by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(FloorV:allocated_through(w2n base+360)(globals v)).
{ exists(heap_next base(n2w 360));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|auto]. }
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Alloc Mu).
exists base;split;[rewrite(run_keeps_key _ _ (proj1(proj2(proj2 fork_site_checked)))(fork_suffix,v) (proj1 Mv) Safe _ _ Tail);exact Ptr|].
exact(credit_check_sound _ (unrelated_heap_floor _) _ (fork_floor_sound _) _ Suf v t _ Mv FloorV Tail Logic.I).
Qed.
End Qz603.

Module Qz604.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz41a Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz603 Qz44d Qz44c Qz8.
Definition before_fork_calls:=fst(split_sequence 12 following_initializers).
Definition fork_call:prog 64:=Call(Some(None,None))(strlit "fork_init")[].
Example fork_call_position:snd(split_sequence 12 following_initializers)=Seq fork_call panLang.Skip /\arena_check checkpoint_env before_fork_calls=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem startup_allocates_precompiles {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(startup_prefix,s)=(None,t) ->precompiles_allocated t.
Proof.
intros M Base Run;change(evaluate(Seq first_initializer following_initializers,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(first_initializer,s)) as[[stop|]u] eqn:First in Run;[discriminate|].
pose proof(first_initializer_arenas s u M Base First) as Init;pose proof(mapped_preserved _ _ _ _ First M) as Mu.
rewrite(split_sequence_evaluate 12 following_initializers u) in Run;change(evaluate(Seq before_fork_calls(Seq fork_call panLang.Skip),u)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(before_fork_calls,u)) as[[stop|]v] eqn:Initializers in Run;[discriminate|].
destruct(arena_check_sound checkpoint_env checkpoint_env_sound _ (proj2 fork_call_position) u v None Mu Init Initializers Logic.I) as(hp & fp & sp & Ptr & Ord).
pose proof(mapped_preserved _ _ _ _ Initializers Mu) as Mv.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(fork_call,v)) as[[stop|]z] eqn:Fork in Run;[discriminate|].
rewrite evaluate_eqn in Run;injection Run as <-.
destruct(ordinary_call_exit _ _ _ _ _ Fork Logic.I) as(vs & p & ls & rt & ret & mid & A & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([], (fork_code,One))) by(vm_compute;reflexivity).
pose proof(mapped_body v _ _ _ _ _ _ _ _ (proj1 Mv) Fn L) as ->.
change(precompiles_allocated mid);apply(fork_allocates_precompiles (set_locals ls(dec_clock v)) mid ret Mv);[|exact Body].
exists hp;split;[exact(proj1 Ptr)|change(0<=w2n hp<=scratchStart);unfold ordered_arenas in Ord;lia].
Qed.
End Qz604.

Module Qz605.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz41a Qz3ab Qz335 ProtectedGlobal Qz334.
Import Qz603 Qz44d Qz44c Qz8.
Import Qz604 Qz5be Qz3ae Qz3ac Qz333 Qz3ad Qz332 Qz2f2 Qz318 Qz450.
Import Qz2ef Qz50c Qz2ac Qz44a.
Local Opaque post_fork output_body bind_addresses.
Lemma output_growth {F}(s t:state 64 F) body ls rt ret low:
code s=guest_table ->allocated_through low(globals s) ->
Qz81.entry_call s(strlit "alloc")[Const(n2w 256)] body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
allocated_through(low+256)(globals t).
Proof.
intros C (hp & P & L & H) (vs & Args & Lookup & _) E;cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as(n & Ns & Word & ->).
injection Ns as Eq;subst n.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t _ ret C Word E) as(p & B & Room & Fit & _ & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in B;rewrite P in B;injection B as <-.
specialize(Room H);change(w2n hp+256<=w2n(heap_next hp(n2w 256))) in Room.
eexists;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
Qed.
Lemma post_fork_address_floor {F}(s t:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached post_fork s bind_addresses t ->
allocated_through(low+256)(globals t).
Proof.
intros C Floor Path;destruct output_floor_checks as(Shape & _ & _ & _ & _ & Table & _ & _ & Mark).
rewrite Shape in Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & u & Edge & More)].
- assert(Off:address_mark(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body)=false) by reflexivity;congruence.
- inversion Edge;subst.
+ lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body address_mark writer_family Table _ _ _ _ _ _ C E ltac:(reflexivity)) as Ex end.
pose proof(excluded_reach _ _ Table q (set_locals ls(dec_clock s)) _ _ C Ex More);congruence.
+ lazymatch goal with B:evaluate(_,_)=(Some(panSem.Return _),?z), E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(output_growth s z _ _ _ _ low C Floor E B) as Grow;
lazymatch type of More with reached _ ?st _ _=>refine(address_constructor_floor (low+256) st t (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Grow More) end end.
Qed.
Theorem main_address_allocation {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached main_body s bind_addresses t ->
exists base,FLOOKUP(globals t)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360+256)(globals t).
Proof.
intros M Base Visit;destruct output_floor_checks as(_ & _ & _ & _ & _ & _ & Table & Spine & Mark).
destruct(skipped_init_spine _ _ 14 main_body s bind_addresses t Table (proj1 M) Spine Mark Visit) as(u & E & Path).
destruct(startup_allocates_precompiles s u M Base E) as(base & Ptr & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)(proj1 M)) as C.
destruct fork_site_checked as(_ & _ & Safe & Post);exists base;split.
- rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post Path));exact Ptr.
- exact(post_fork_address_floor u t _ C Floor Path).
Qed.
Theorem source_address_allocation {F}(start t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start bind_addresses t ->
exists base,FLOOKUP(globals t)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360+256)(globals t).
Proof.
intros M Base Path;pose proof(proj1 M) as C;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(b & main & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
exact(main_address_allocation (set_locals ls(dec_clock start)) t M Base More).
Qed.
End Qz605.

Module Qz606.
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
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Definition access_guard:=match after_precompiles with Seq _ (Seq (While g _) _)=>g|_=>Const(n2w 0) end.
Definition access_iteration:=match after_precompiles with Seq _ (Seq (While _ body) _)=>body|_=>panLang.Skip end.
Definition access_key:=match access_iteration with Seq (Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0) end.
Definition access_loop:=While access_guard access_iteration.
Definition after_addresses:=match after_precompiles with Seq _ (Seq _ tail)=>tail|_=>panLang.Skip end.


Import Qz5ba.
Definition access_table {F}(s:state 64 F) tab cap keys nodes order pos next:=
ready_routed_table s tab keys nodes order 20 24 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition access_layout {F}(s:state 64 F) tab:=exists cap keys nodes order pos next,
access_table s tab cap keys nodes order pos next.


Local Opaque guest_table guestAst evaluate.
End Qz606.

Module Qz607.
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
Import Qz4 Qzf0 Qz5bc Qz5bd Qz41a Qz3ab Qz335 ProtectedGlobal Qz334.
Import Qz603 Qz44d Qz44c Qz8.
Import Qz604 Qz5be Qz3ae Qz3ac Qz333 Qz3ad Qz332 Qz2f2 Qz318 Qz450.
Import Qz2ef Qz50c Qz2ac.
Import Qz605 Qz164.
Local Opaque guest_table guestAst evaluate.
Import Qz601 Qz606 Qz603 Qz3ae Qz333 Qz3ad Qz2db Qz2f1 Qz319 Qz31a Qz31b Qz2f0 Qz204 Qz3ab.
Definition address_binding_tail:=Seq panLang.Skip(Seq warm_sender start_warming).
Definition address_insert_mark(p:prog 64):=match p with
|Call _ f [Var Local k;panLang.Load _ _;Const _]=>bool_decide(f=strlit "htab_set")&&bool_decide(k=strlit "aa")
|_=>false end.
Import Qz5ba.
Definition table_after_header:=match function_body guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example table_floor_checks:arena_check table_floor_env table_after_header=true /\
function_body guestFn_htab_new=DecCall(strlit "t") One(strlit "alloc")[Const(n2w 88)]table_after_header /\
check_marks [] address_binding_tail=true /\writes_other_heap address_binding_tail=true /\
excludes_site mem_init_mark after_fork_routine address_binding_tail=true /\
forallb(excluded_entry address_insert_mark writer_family)(functions guestAst)=true /\address_insert_mark(warm_key access_key)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






Lemma address_header_floor {F}(s t:state 64 F) tab ret:mapped s ->heap_ptr_at s tab ->w2n tab<=w2n heap_limit ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n tab+88)(globals t).
Proof.
intros M Hp Lim Run;destruct table_floor_checks as(Checked & Shape & _);rewrite Shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & sh & val & z & fin & Args & Lookup & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
rewrite(proj1 M) in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as(n & Ns & Word & ->);injection Ns as Eq;subst n.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en z (n2w 88) val (proj1 M) Word Body) as(p & Ptr & Room & Fit & _ & _ & Gl).
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Lim);change(w2n tab+88<=w2n(heap_next tab(n2w 88))) in Room.
assert(Floor:allocated_through(w2n tab+88)(globals z)).
{ exists(heap_next tab(n2w 88));split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|lia]. }
lazymatch type of Tail with evaluate(_,?st)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (table_floor_env_sound _) _ Checked st fin _ (mapped_preserved _ _ _ _ Body M) Floor Tail Logic.I) end.
Qed.
End Qz607.

Module Qz608.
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
Definition early_calls f:=List.existsb(fun k=>bool_decide(f=k))(map strlit ["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition trie_scratch_mark (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "scratch_mark") || bool_decide(k=strlit "nd") && bool_decide(f=strlit "alloc")
|Dec k _ _ _=>bool_decide(k=strlit "k")
|If (Cmp _ (Var Local k) _) _ _=>bool_decide(k=strlit "found")
|_=>false end.
Example early_trie_exclusion:forallb(excluded_entry trie_scratch_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_early_call {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site trie_scratch_mark early_calls a=true ->trie_scratch_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_trie_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_trie_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
trie_scratch_mark p=true ->reached Qz1e.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_early_call first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_early_call sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_early_call sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import Qz410 Qz2ac Qz40c.


Import SourceSemantics.
Import Qz5eb.
Local Transparent guest_table.
Local Opaque guestAst.
End Qz608.

Module Qz609.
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
Section InitializedHeap.
Variable observe:prog 64->bool.
Hypothesis writers:forallb(excluded_entry observe writer_family)(functions guestAst)=true.
Hypothesis initializers:forallb(excluded_entry observe init_only)(functions guestAst)=true.
Hypothesis first:excludes_site observe init_only first_initializer=true.
Hypothesis root_off:observe Qz1e.entry_call=false.
Hypothesis body_off:observe(Seq first_initializer after_mem_init)=false.
Theorem source_selected_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
observe p=true ->reached Qz1e.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[congruence|].
inversion Edge2;subst.
- pose proof(excluded_reach observe init_only initializers first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) first More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel observe writers InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

End InitializedHeap.
End Qz609.

Module Qz60a.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Definition driver_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq frame_loop driver_return.
End Qz60a.

Module Qz60b.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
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
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import words.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz7f Qzc Qz80 Qz81 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Definition root_structure {F}(s:state 64 F):=exists ev rec,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell s rec 16=panSem.Word(n2w 0).
Definition word_root_cap:N:=2^65.


Lemma root_structure_potential {F}(s:state 64 F):root_structure s ->exists n,gas_potential s n /\n<=word_root_cap.
Proof.
intros(ev & rec & E & R & K);exists(chain_weight s [(ev,rec)]);split.
- exists ev,rec,[(ev,rec)];repeat split;try assumption;constructor;exact K.
- change(cell_nat s ev 64+cell_nat s ev 192+1+runnable_bit s ev rec+0<=word_root_cap).
assert(Max:forall off,cell_nat s ev off<2^64).
{ intros off;unfold cell_nat;destruct(gas_cell s ev off) as[w];exact(w2n_lt w). }
specialize (Max 64) as Gas;specialize(Max 192) as Spill;unfold runnable_bit,word_root_cap;destruct(_ && _)%bool;lia.
Qed.
End Qz60b.

Module Qz60c.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz479 Qz478 Qz55 Qz81 Qze1 Qz31e Qz5 Qz3.
Import Qz5f3 Qz365.
Fixpoint invariant_check (leaf:prog 64->bool)(callee:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>invariant_check leaf callee a &&invariant_check leaf callee b
|While _ b=>ordinary_with_bytes b &&invariant_check leaf callee b
|Dec _ _ _ b=>invariant_check leaf callee b
|DecCall _ _ f _ b=>callee f &&invariant_check leaf callee b
|Call(Some(dst,None))f _=>local_destination dst &&callee f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Variables (leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->preserves_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_invocation root start P p f args.
Theorem invariant_check_sound p:invariant_check leaf callee p=true ->preserves_phrase root start P p.
Proof.
induction p;cbn [invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q) eqn:H;[intro;exact(leaves q H)|] end;try discriminate.
- intro Q;apply preserves_decl;[exact same|auto].
- rewrite andb_true_iff;intros(A & B);apply preserves_seq;auto.
- rewrite andb_true_iff;intros(A & B);apply preserves_if;auto.
- rewrite andb_true_iff;intros(K & B);apply preserves_ordinary_while;[exact same|exact K|auto].
- lazymatch goal with |-context[match ?kind with _=>_ end]=>destruct kind as[[dst [handler|]]|] end;try discriminate.
rewrite andb_true_iff;intros(L & K);apply preserves_plain_call;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q);apply preserves_bound_call;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.
End Qz60c.

Module Qz60d.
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
Import Qz4f5 Qz3e2 Qz60c Qz479 Qz473 Qz477 Qz31e.
Definition prologue_writers:list funname:=[strlit "move_ether";strlit "emit_transfer_log";strlit "run_precompile"].
Definition prologue_mutates f:=existsb(fun k=>bool_decide(f=k))prologue_writers.
Definition prologue_reads f:=if prologue_mutates f then false else arithmetic_reader 3 f.
Local Opaque guest_table arithmetic_reader prologue_mutates.
Lemma prologue_reader_sound {F}:@read_env F prologue_reads.
Proof. intros f R;unfold prologue_reads in R;destruct(prologue_mutates f) eqn:E in R.
- discriminate R.
- exact(@arithmetic_reader_sound F 3 f R). Qed.
Local Transparent arithmetic_reader prologue_mutates guest_table.
Definition prologue_plan:=invariant_check (arithmetic_read_only prologue_reads)(fun f=>prologue_reads f ||prologue_mutates f).
Example reflected_prologue:prologue_plan prologue=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque arithmetic_reader prologue_reads prologue_mutates guest_table.
Definition prologue_actions {F}(entry:state 64 F) ev rec cap:=forall site f args,
prologue_mutates f=true ->calls_here site f args ->
preserves_invocation prologue entry (fun s=>root_credit s ev rec cap)site f args.
Theorem prologue_root_credit {F}(entry z:state 64 F) ev rec cap r:
code entry=guest_table ->root_credit entry ev rec cap ->prologue_actions entry ev rec cap ->
evaluate(prologue,entry)=(r,z) ->prologue_exit r ->root_credit z ev rec cap.
Proof.
intros Code Fund Actions Body End.
set(P:=fun s:state 64 F=>root_credit s ev rec cap).
assert(Frame:forall s t,memory_globals t=memory_globals s ->P s ->P t) by(intros;unfold P in *;eapply root_credit_frame;eassumption).
assert(Quote:preserves_phrase prologue entry P prologue).
{ refine(invariant_check_sound prologue entry P Frame (arithmetic_read_only prologue_reads)(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q s rr t At Credit Run Flow;apply(Frame s t);[|exact Credit].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F) p Q s t rr (path_code _ _ Code _ _ At) Run).
- intros site f args K Here;apply orb_true_iff in K as[Read|Mut];[|exact(Actions site f args Mut Here)].
intros s p ls rt rr t At Credit Enter Run Flow;destruct Enter as(vs & Args & Look & Tick).
pose proof(path_code _ _ Code _ _ At) as Cs;rewrite Cs in Look.
apply(Frame s t);[|exact Credit];exact(prologue_reader_sound f Read vs p ls rt Look (set_locals ls(dec_clock s)) t rr Cs Run). }
apply(Quote entry r z (reached_root _ _) Fund Body);destruct r;[exact End|contradiction].
Qed.
End Qz60d.

Module Qz60e.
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
Definition singleton_root {F}(s:state 64 F) ev rec:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell s rec 16=panSem.Word(n2w 0).
Lemma single_root_credit {F}(s:state 64 F) ev rec:singleton_root s ev rec <->root_credit s ev rec word_root_cap.
Proof.
split.
- intros(E & C & K);split;[split;[exact E|split;[exact C|constructor;exact K]]|].
assert(Max:forall off,cell_nat s ev off<2^64) by(intros off;unfold cell_nat;destruct(gas_cell s ev off) as[w];exact(w2n_lt w)).
pose proof(Max 64);pose proof(Max 192);unfold word_root_cap,spendable;lia.
- intros((E & C & Ch) & Gas);split;[exact E|split;[exact C|]].
inversion Ch as[ec rc K|ec rc par pr kind msg fs NZ L Older];subst;[exact K|inversion Older].
Qed.
Lemma protected_root_tag {F} root(start:state 64 F) site f args ev rec:
code start=guest_table ->leaves_active f=true ->
(forall s p ls rt,reached root start site s ->Qz81.entry_call s f args p ls rt ->
singleton_root s ev rec ->table_writes_separate p(set_locals ls(dec_clock s))(rec+n2w 16)%w) ->
preserves_invocation root start (fun s=>root_credit s ev rec word_root_cap) site f args.
Proof.
intros Code Allowed Foot s p ls rt r t At Credit Enter Run Flow;apply single_root_credit in Credit.
pose proof(path_code _ _ Code _ _ At) as Cs;set(en:=set_locals ls(dec_clock s)) in *.
pose proof(run_memory_cell p en (rec+n2w 16)%w Cs (Foot s p ls rt At Enter Credit) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter) r t Run) as Mem.
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (p,en) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
apply single_root_credit;destruct Credit as(E & C & K);unfold singleton_root;rewrite(G _ (proj1 active_writer_table)),(G _ (proj2 active_writer_table));split;[exact E|split;[exact C|unfold gas_cell;rewrite Mem;exact K]].
Qed.
End Qz60e.

Module Qz60f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz18 Qz76 Qz334 Qz4e Qz63 Qz2ef Qz2ba Qzde Qz1.
Open Scope N_scope.
Definition scratch_order cap (gs:fmap mlstring (panSem.v 64)):=exists fp sp,
FLOOKUP gs (strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP gs (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=cap.
Lemma order_unrelated cap gs key v:safe_destination Global key=true ->
scratch_order cap gs ->scratch_order cap (gs |+ (key,v)).
Proof.
intros H(fp & sp & Fp & Sp & Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Definition constructor_allocators f:=bool_decide(f=strlit "scratch_alloc" \/ f=strlit "frame_mem_alloc").
Lemma allocator_order {F} cap:@credit_env (scratch_order cap) F constructor_allocators.
Proof.
intros f H vs p ls sh L s t v Map (fp & sp & Fp & Sp & Ord) Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as(n & _ & Arg & ->).
destruct(scratch_sized_return n (set_locals ls s) t v (proj1 Map) Arg Run) as(old & low & S & Fp' & Low & Room & _ & _ & G).
cbn [globals set_locals] in S;cbn [globals set_locals] in Fp'.
rewrite Sp in S;injection S as <-;rewrite Fp in Fp';injection Fp' as <-;specialize(Room (proj1 Ord)).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;cbn [globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as(n & _ & Arg & ->).
destruct(ordered_frame_mem_return (set_locals ls s) t v (proj1 Map) Run) as(old & q & _ & _ & _ & G & high & S & Low).
cbn [globals set_locals] in S;rewrite Sp in S;injection S as <-.
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn [globals set_locals];repeat split;try assumption;lia.
Qed.
Definition constructor_routines:=List.fold_left add_arena_routine
[strlit "memzero";strlit "compute_jumpdests";strlit "lst_new_scratch";strlit "htab_new_scratch";strlit "htab_count"] constructor_allocators.
Lemma constructor_routines_order {F} cap:@credit_env (scratch_order cap) F constructor_routines.
Proof. exact(fold_property _ _ (extend_credit_env _ (order_unrelated cap)(F:=F)) _ _ (allocator_order cap)). Qed.
Example constructor_order_checked:arena_check constructor_routines frame_constructor_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem constructor_tail_order {F} cap:@credit_effect (scratch_order cap) F frame_constructor_tail.
Proof. exact(credit_check_sound _ (order_unrelated cap) _ (constructor_routines_order cap) _ constructor_order_checked). Qed.
Import Qz67 Qz40 Qz4e8.
Theorem frame_new_cells_and_order {F} (s t:state 64 F) ret:mapped s ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child.
Proof.
intros Map Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Mark Map).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next) as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Mark' Mu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next') as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code v) in Look;rewrite(proj1 Mv),scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(mapped_preserved _ _ _ _ Alloc Mv) as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a) in Alloc end.
destruct(scratch_sized_return (n2w 280) alloc_entry _ _ (proj1 Mv) eq_refl Alloc) as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=scratch_base(n2w 280)p) in *.
assert(Order:scratch_order (w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a) in Rest end.
assert(Base:has_word en (strlit "e") child) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists child;split.
- eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(constructor_tail_order (w2n child) en last'' _ Mz Order Rest Logic.I)|apply constructor_cells].
+ exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) en last'' child ret Mz Base Rest).
+ exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) en last'' child ret Mz Base Rest).
Qed.
End Qz60f.

Module Qz610.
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

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Theorem frame_open_record_cells {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child.
Proof.
intros Map Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_cells_and_order entry u val Map New) as (child & -> & Arena & Cells).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
destruct Position as(ptr & Cur & Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|exact(conj Gap Cells)]]].
Qed.
Theorem frame_open_record_gap {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child.
Proof. intros M E R K Msg Run;destruct(frame_open_record_cells s t parent kind msg ret M E R K Msg Run) as(child & rec & Ret & Ev & Cur & Gap & _);exists child,rec;auto. Qed.
End Qz610.

Module Qz611.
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
Lemma singleton_root_frame {F}(s t:state 64 F) ev rec:memory_globals t=memory_globals s ->singleton_root s ev rec ->singleton_root t ev rec.
Proof. intros Eq R;apply single_root_credit;apply(root_credit_frame s t ev rec word_root_cap Eq),single_root_credit,R. Qed.
End Qz611.

Module Qz612.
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
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Theorem root_fee_body {F}(s t:state 64 F) ev rec cap amount r:
mapped s ->root_credit s ev rec cap ->separated_records ev rec [] ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->finish_or_error r ->root_credit t ev rec cap.
Proof.
intros M (Ch & Gas) Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(charge_placed_chain s t ev rec [] amount ret M Ch Geo A Run) as(Ct & _);split;[exact Ct|].
destruct(gas_cell s ev 64) as[before] eqn:B;pose proof(proj1 Ch) as Ev.
destruct(charge_gas_debit s t ev before amount ret Ev A (frame_slot_read s ev 64 before Ev (scalar_frame_access s ev 64 M (proj1 Geo) ltac:(lia) eq_refl) B) Run) as(after & Cell & Debit).
destruct(charge_gas_frame s t ev ret Ev Run) as(_ & Keep);pose proof(proj1(placed_basic _ _ _ Geo)) as Room.
unfold spendable,cell_nat,gas_cell in *;rewrite Cell,Keep by(intro E;apply(f_equal w2n) in E;rewrite !frame_address in E by lia;lia);rewrite B in Gas;lia.
- exact(root_credit_frame s t _ _ _ (charge_exception_unchanged _ _ _ _ (proj1 M) Run) (conj Ch Gas)).
Qed.
Lemma entered_fee_word {F}(s:state 64 F) f xs p ls rt:
code s=guest_table ->(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
Qz81.entry_call s f xs p ls rt ->
exists amount,has_word(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names (vs & Args & L & Tick).
assert(Fn:exists b,FLOOKUP guest_table f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(function_body guestFn_charge_gas)|exists(function_body guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:K in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in K as(_ & K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst end.
match goal with H: _=shape_of ?arg |- _=>destruct(shaped_one arg (eq_sym H)) as[w ->];exists w;reflexivity end.
Qed.
Theorem root_fee_invocation {F} root(start:state 64 F) site args ev rec cap:
mapped start ->separated_records ev rec [] ->
preserves_invocation root start (fun s=>root_credit s ev rec cap)site(strlit "charge_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Body End.
assert(Ms:mapped s) by(split;[exact(path_code _ _ (proj1 M) _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(proj2 M)]).
destruct(entered_fee_word s _ args p ls rt (proj1 Ms) (or_introl eq_refl) Enter) as(w & A).
destruct Enter as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn L) as ->.
exact(root_fee_body (set_locals ls(dec_clock s)) t ev rec cap w r Ms (root_credit_frame s (set_locals ls(dec_clock s)) ev rec cap eq_refl Credit) Geo A Body End).
Qed.
End Qz612.

Module Qz613.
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
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import list.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz55 Qz54 Qz40.

Import Qz473.
Import Qz3e4 Qz17c Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde Qz50 Qz8c Qz3d1.
Import lemmas.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 ProtectedGlobal Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.
Import Qz3c9 Qz1ae Qz3c4 Qz3c7.
Theorem meter_after_frame_writes {F}(s t:state 64 F) ev rec tail offsets:
current_chain s ev rec tail ->separated_records ev rec tail ->globals t=globals s ->
(forall i,List.In i offsets ->i<280 /\i<>104) ->
(forall addr,(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
spendable t ev<=spendable s ev ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Ch) Geo Gl R Writes Bound;destruct(placed_basic _ _ _ Geo) as(Room & Head & Older).
assert(Keep:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Writes;intros i I;apply separated_live_slot;try assumption;exact(proj1(R i I)). }
assert(Flag:cell_nat t ev 104=cell_nat s ev 104).
{ unfold cell_nat,gas_cell;rewrite Writes;[reflexivity|intros i I Eq;destruct(R i I) as(L & N);apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia]. }
assert(Bits:runnable_bit t ev rec=runnable_bit s ev rec).
{ unfold runnable_bit;rewrite Flag;unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split;[split;[rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|]]|].
- apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Ch);[intros f [<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(frame_weight t (ev,rec)+chain_weight t tail<=frame_weight s (ev,rec)+chain_weight s tail).
rewrite(total_footprint s t tail _ Older Keep);unfold frame_weight;cbn [fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Qz613.

Module Qz614.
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
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Qz612 Qz497 Qz49a Qz498 Qz3c7 Qz613 Qz18d Qzde Qz51 Qz50 Qz18e.
Theorem root_state_fee_body {F}(s t:state 64 F) ev rec cap amount r:
mapped s ->root_credit s ev rec cap ->separated_records ev rec [] ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_state_gas,s)=(r,t) ->finish_or_error r ->root_credit t ev rec cap.
Proof.
intros M (Ch & Gas) Geo A Run End;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(placed_state_charge s t ev rec [] amount ret M Ch Geo A Run) as(Ct & _);split;[exact Ct|].
destruct(gas_cell s ev 64) as[reg] eqn:R;destruct(gas_cell s ev 72) as[bank] eqn:B;destruct(gas_cell s ev 192) as[spill] eqn:S.
exact(N.le_trans _ _ _ (saturated_charge_credit s t ev reg bank spill amount ret (proj1 M) (proj1 Ch) A (frame_gas_slot_access s ev M (proj1 Geo)) (conj R(conj B S)) Run) Gas).
- change(tag=strlit "EvmErr") in End;subst tag;exact(root_credit_frame s t _ _ _ (state_charge_exception_unchanged _ _ _ (proj1 M) Run) (conj Ch Gas)).
Qed.
Theorem root_state_fee_invocation {F} root(start:state 64 F) site args ev rec cap:
mapped start ->separated_records ev rec [] ->
preserves_invocation root start (fun s=>root_credit s ev rec cap)site(strlit "charge_state_gas")args.
Proof.
intros M Geo s p ls rt r t At Credit Enter Run End.
assert(Ms:mapped s) by(split;[exact(path_code _ _ (proj1 M) _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(proj2 M)]).
destruct(entered_fee_word s _ args p ls rt (proj1 Ms) (or_intror eq_refl) Enter) as(w & A).
destruct Enter as(vs & _ & L & _);pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) (gas_fee_lookup true) L) as ->.
set(en:=set_locals ls(dec_clock s)) in *;exact(root_state_fee_body en t ev rec cap w r Ms (root_credit_frame s en _ _ _ eq_refl Credit) Geo A Run End).
Qed.
Definition clear_root_spill:=panLang.Store(gas_addr(strlit "ev")192)(panLang.Const(n2w 0)).
Lemma clear_root_spill_funding {F} root(start:state 64 F) ev rec cap:separated_records ev rec [] ->
preserves_phrase root start (fun s=>root_credit s ev rec cap) clear_root_spill.
Proof.
intros Geo s r t At (Ch & Gas) Run Flow.
assert(N:r=None).
{ destruct r as[[| | | |v|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(frame_statement_exit clear_root_spill eq_refl _ _ _ Run)|exact(store_no_exception _ _ _ _ _ _ Run)]. }
subst r;destruct(store_keeps_bindings _ _ _ _ Run) as(_ & G).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ ev 192 (proj1 Ch)) (eq_refl:eval s (panLang.Const(n2w 0))=_) Run) as(_ & Zero & Keep).
pose proof(proj1(placed_basic _ _ _ Geo)) as Room.
assert(Other:memory t(ev+n2w 64)%w=memory s(ev+n2w 64)%w) by(apply Keep;intro E;apply(f_equal w2n) in E;rewrite !frame_address in E by lia;lia).
assert(S:spendable t ev<=spendable s ev) by(unfold spendable,cell_nat,gas_cell;rewrite Other,Zero;cbn;lia).
split;[|lia];apply(proj1(meter_after_frame_writes s t ev rec [] [192] Ch Geo G ltac:(intros i [<-|[]];split;lia) ltac:(intros a Away;apply Keep;apply Away;left;reflexivity) S)).
Qed.
End Qz614.

Module Qz615.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz479 Qz478 Qz55 Qz81 Qze1 Qz31e Qz5 Qz3.
Import Qz60c Qz5f3 Qz365.
Fixpoint invariant_sites (leaf:prog 64->bool)(p:prog 64):list(prog 64):=
if leaf p then [p] else match p with
|Seq a b|If _ a b=>invariant_sites leaf a++invariant_sites leaf b
|Dec _ _ _ b|While _ b=>invariant_sites leaf b
|DecCall _ _ _ _ b=>p::invariant_sites leaf b
|Call _ _ _=>[p]
|_=>[] end.
Theorem checked_sites_sound {F} root(start:state 64 F) (P:state 64 F->Prop)
(same:forall s t,memory_globals t=memory_globals s ->P s ->P t) leaf callee p:
invariant_check leaf callee p=true ->
(forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->preserves_phrase root start P q) ->
(forall q f args,List.In q(invariant_sites leaf p) ->callee f=true ->calls_here q f args ->preserves_invocation root start P q f args) ->
preserves_phrase root start P p.
Proof.
induction p;cbn [invariant_check invariant_sites];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q) eqn:H;[intros _ L _;exact(L q (or_introl eq_refl) H)|] end;try discriminate.
- intros Q L C;apply preserves_decl;[exact same|auto].
- rewrite andb_true_iff;intros(A & B) L C;apply preserves_seq;[apply IHp1|apply IHp2];try assumption;
intros;eapply L || eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(A & B) L C;apply preserves_if;[apply IHp1|apply IHp2];try assumption;
intros;eapply L || eapply C;try eassumption;apply in_or_app;auto.
- rewrite andb_true_iff;intros(K & Q) L C;apply preserves_ordinary_while;[exact same|exact K|auto].
- destruct o as[[dst [h|]]|];try discriminate;rewrite andb_true_iff;intros(D & K) L C.
apply preserves_plain_call;[exact same|exact D|apply C;[left;reflexivity|exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q) L C;apply preserves_bound_call;[exact same|apply C;[left;reflexivity|exact K|split;reflexivity]|].
apply IHp;[exact Q|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Qz615.

Module Qz616.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz60c Qz318 Qz17c Qz3e4 Qz17b Qz55 Qz56 Qz615 Qz4f5.
Definition is_ordinary_fee f:=bool_decide(f=strlit "charge_gas").
Definition away_from_fee:=excludes_site (fun _=>false)(fun f=>negb(is_ordinary_fee f)).
Definition protected_gas_phrase (p:prog 64):=away_from_fee p &&checked_writes p &&
keeps_key(strlit "ev")leaves_active p &&keeps_key(strlit "cur_cont")leaves_active p.
Definition precompile_body_quote:=invariant_check protected_gas_phrase leaves_active.
Definition precompile_callee_quote f:=match FLOOKUP guest_table f with
|Some(_,(p,_))=>precompile_body_quote p|None=>false end.
Definition precompile_dispatch:=function_body guestFn_run_precompile.
Definition pure_statement:=arithmetic_read_only no_reads.
Definition precompile_dispatch_quote:=invariant_check pure_statement precompile_callee_quote precompile_dispatch.
Example complete_precompile_funding_plan:precompile_dispatch_quote=true.
Proof. vm_compute;reflexivity. Qed.
End Qz616.

Module Qz617.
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
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Qz616 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477.
Definition funding_writes {F}(p:prog 64)(s:state 64 F) ev rec:=
forall a,List.In a(root_funding_words ev rec) ->table_writes_separate p s a.


Lemma pure_funding_phrase {F} root(start:state 64 F) p ev rec cap:code start=guest_table ->
pure_statement p=true ->preserves_phrase root start (fun s=>root_credit s ev rec cap)p.
Proof.
intros C Q s r t At Fund E _;apply(root_credit_frame s t _ _ _);[|exact Fund].
exact(arithmetic_read_only_sound _ (@no_reads_sound F) p Q s t r (path_code _ _ C _ _ At) E).
Qed.






Local Opaque guest_table guestAst precompile_dispatch precompile_body_quote.


Local Opaque precompile_callee_quote.
End Qz617.

Module Qz618.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz60c Qz318 Qz17c Qz3e4 Qz17b Qz55 Qz56 Qz615 Qz4f5.
Import words.
Import asm.
Import panLang.
Import Qz36d Qz8c.
Open Scope N_scope.
Definition spill_reset(p:prog 64):=match p with panLang.Store(Op Add [Var Global name;Const i])(Const w)=>
bool_decide(name=strlit "ev") &&bool_decide(i=n2w 192) &&bool_decide(w=n2w 0)|_=>false end.
Definition depth_helper f:=bool_decide(f=strlit "set_delegation") ||bool_decide(f=strlit "prepare_dispatch").
Definition fee_name f:=bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "charge_state_gas").
Definition depth_plain_name f:=negb(depth_helper f ||fee_name f).
Definition depth_protected p:=excludes_site spill_reset depth_plain_name p &&checked_writes p &&
keeps_key(strlit "ev")leaves_active p &&keeps_key(strlit "cur_cont")leaves_active p.
Definition depth_leaf p:=spill_reset p ||depth_protected p.
Definition depth_helper_analysis:=invariant_check depth_leaf leaves_active.
Definition depth_lookup (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) f:=match FLOOKUP tab f with Some(_,(p,_))=>depth_helper_analysis p|None=>false end.
Definition depth_call f:=if depth_helper f then depth_lookup guest_table f else leaves_active f.
End Qz618.

Module Qz619.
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
Import Qz18e Qz47a Qz47b Qz50 Qz49b Qz49c Qzef Qz2ec.
Import list.
Import Qz616 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477.
Import Qz36d Qz618 Qz614 Qz617 Qz5f3 Qz329 Qz4a0.
Lemma spill_reset_exact p:spill_reset p=true ->p=clear_root_spill.
Proof.
intro H;unfold spill_reset in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & I) & W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
















Local Opaque guest_table depth_prepare depth_helper_analysis.
End Qz619.

Module Qz61a.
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
Import Qz610 Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Definition save_state_usage:prog 64:=Store (gas_addr(strlit "ev")200)(Var Local(strlit "used")).
Definition save_reservoir:prog 64:=Store (increment(strlit "msg")(n2w 48))(gas_load(strlit "ev")72).
Import asm.
Import panLang.
Definition usage_store(p:prog 64):=match p with Store(Op Add [Var Global e;Const i])(Var Local used)=>
bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition reservoir_store(p:prog 64):=match p with Store(Op Add [Var Local m;Const i])(panLang.Load One(Op Add [Var Global e;Const j]))=>
bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition direct_prepare p:=pure_statement p ||(usage_store p ||spill_reset p ||reservoir_store p).
Import Qz619.
Lemma prepare_store_exact p:(usage_store p ||spill_reset p ||reservoir_store p)%bool=true ->
p=save_state_usage \/p=clear_root_spill \/p=save_reservoir.
Proof.
intros Q;apply orb_true_iff in Q as[Q|Q].
- apply orb_true_iff in Q as[Q|Q];[left|right;left;exact(spill_reset_exact p Q)].
unfold usage_store in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as((A & B) & C);
apply bool_decide_spec in A,B,C;subst;reflexivity.
- right;right;unfold reservoir_store in Q;solve_mark_match Q;repeat rewrite andb_true_iff in Q;destruct Q as(((A & B) & C) & D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition preparation_callee f:=depth_helper f || bool_decide(f=strlit "frame_state_gas_used").
Example direct_prepare_plan:invariant_check direct_prepare preparation_callee depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.


Definition reservoir_tag_separate {F}(en:state 64 F) ev rec:=forall s msg,reached depth_prepare en save_reservoir s ->
singleton_root s ev rec ->has_word s(strlit "msg")msg ->(rec+n2w 16)%w<>(msg+n2w 48)%w.
Lemma normal_store_flow {F} a v (s t:state 64 F) r:evaluate(Store a v,s)=(r,t) ->launch_flow r ->r=None.
Proof. intros Run Flow;destruct r as[[| | | |x|tag exn|event]|];try contradiction;try reflexivity;exfalso;[exact(frame_statement_exit (Store a v) eq_refl _ _ _ Run)|exact(store_no_exception _ _ _ _ _ _ Run)]. Qed.
Lemma frame_store_keeps_tag {F} off value (s t:state 64 F) ev rec:mapped s ->singleton_root s ev rec ->
w2n rec+104<=w2n ev ->handler_frame_cells ev -> off<=216 ->
evaluate(Store(gas_addr(strlit "ev")off)value,s)=(None,t) ->singleton_root t ev rec.
Proof.
intros M (E & R & Tag) Gap (Room & Cells) Small Run;destruct(store_keeps_bindings _ _ _ _ Run) as(_ & G).
unfold singleton_root;rewrite G;split;[exact E|split;[exact R|unfold gas_cell]].
assert(L:w2n ev<=w2n(ev+n2w off)%w) by(rewrite frame_slot_offset by lia;lia).
rewrite(store_above s t _ _ _ (w2n ev) M (gas_address_eval s _ ev off E) L Run);[exact Tag|rewrite frame_slot_offset by lia;lia].
Qed.
Lemma reservoir_keeps_tag {F}(en s t:state 64 F) ev rec:mapped s ->singleton_root s ev rec ->handler_frame_cells ev ->
reservoir_tag_separate en ev rec ->reached depth_prepare en save_reservoir s ->evaluate(save_reservoir,s)=(None,t) ->singleton_root t ev rec.
Proof.
intros M Root (_ & Cells) Layout At Run;destruct Root as(E & R & Tag).
destruct(gas_cell s ev 72) as[w] eqn:V.
assert(D:memaddrs s(ev+n2w 72)%w) by(rewrite(proj2 M);apply Cells;try lia;reflexivity).
pose proof(frame_slot_read s ev 72 w E D V) as Read.
assert(Arg:exists msg,has_word s(strlit "msg")msg).
{ pose proof Run as A;unfold save_reservoir in A;rewrite evaluate_eqn in A;cbn [evaluate_body increment eval extra.OPT_MMAP] in A.
destruct(FLOOKUP(locals s)(strlit "msg")) as [[[m]| |]|] eqn:L;try discriminate A;exists m;exact L. }
destruct Arg as(msg & Msg);destruct(store_keeps_bindings _ _ _ _ Run) as(_ & G).
destruct(stored_word s t _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) Read Run) as(_ & _ & Keep).
unfold singleton_root;rewrite G;split;[exact E|split;[exact R|unfold gas_cell;rewrite Keep;[exact Tag|exact(Layout s msg At (conj E(conj R Tag)) Msg)]]].
Qed.
End Qz61a.

Module Qz61b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Section LocalReach.
Variable key:mlstring.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Fixpoint scoped_slot(p:prog 64):bool:=match p with
|Seq a b=>framed key a && scoped_slot a && scoped_slot b
|If _ a b=>scoped_slot a && scoped_slot b
|Dec k _ _ b=>negb(bool_decide(key=k)) && scoped_slot b
|DecCall k _ f _ b=>allow f && negb(bool_decide(key=k)) && scoped_slot b
|Store _ _=>true
|_=>excludes_site mark allow p end.
Local Opaque guest_table evaluate.
Theorem scoped_slot_sound {F} p:scoped_slot p=true ->forall(s t:state 64 F) q,
code s=guest_table ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Check At);congruence];
destruct(reach_first _ _ _ _ At) as[(_ & ->)|(a & u & Step & More)];try reflexivity;
pose proof(child_code _ _ _ _ C Step) as Cu;cbn [scoped_slot] in Check;
repeat rewrite andb_true_iff in Check.
- destruct Check as(D & Ok);inversion Step;subst.
rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
- inversion Step.
- destruct Check as((Fr & L) & R);inversion Step;subst.
+ exact(IHp1 L _ _ _ Cu More Q).
+ rewrite(IHp2 R _ _ _ Cu More Q);eapply framed_sound;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L & R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Allowed & D) & Ok);inversion Step;subst.
+ match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
Qed.
End LocalReach.
End Qz61b.

Module Qz61c.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz318 Qz36d.
Open Scope N_scope.

Definition may_raise_revert (p:prog 64):bool :=
match p with
|Raise tag e=> bool_decide(tag=strlit "EvmErr") &&
match e with Const w=>bool_decide(w=n2w 1)|_=>true end
|_=>false end.

Fixpoint source_callees(p:prog 64):list funname:=
match p with Seq a b | If _ a b=>source_callees a ++ source_callees b
|While _ b | Dec _ _ _ b=>source_callees b
|DecCall _ _ f _ b | Call(Some(_,Some(_,(_,b)))) f _=>f::source_callees b
|Call _ f _=>[f]|_=>[] end.
Definition add_preparation_children names:=
let kept f:=existsb(fun g=>bool_decide(f=g))names in
let calls:=flat_map(fun d=>if kept(fst d) then source_callees(fst(snd(snd d))) else [])(functions guestAst) in
filter(fun f=>kept f || existsb(fun g=>bool_decide(f=g))calls)(map fst (functions guestAst)).
Fixpoint grow_preparation k names:=match k with O=>names|S n=>grow_preparation n (add_preparation_children names) end.
Definition closed_preparation_set:=Eval vm_compute in grow_preparation 30 [strlit "depth0_prepare"].
Definition checked_preparation_members (f:funname):=existsb(fun g=>bool_decide(f=g))closed_preparation_set.
Example closed_preparation_members:forallb(excluded_entry may_raise_revert checked_preparation_members)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Example preparation_revert_source_check:excludes_site may_raise_revert checked_preparation_members depth_prepare=true.
Proof. vm_compute;reflexivity. Qed.
End Qz61c.

Module Qz61d.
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

Import Qzf2 Qz2c3 Qz18 Qz2b6 Qz2b7.
Import Qz1bf Qz2c0 Qza1 Qz60f Qz2c4 Qz2c2 Qz76 Qz2ef Qz2e1 Qz2ba Qz3e9.
Lemma constructor_allocator_arenas {F}:@arena_env F constructor_allocators.
Proof.
intros f H vs pc ls sh L s t ret M A Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L) as(n & _ & Arg & ->).
exact(scratch_preserves_arenas (set_locals ls s)t n ret A (proj1 M) Arg Run).
- assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as(n & _ & Arg & ->).
exact(frame_allocation_ordered (set_locals ls s)t ret (proj1 M) A Run).
Qed.
Definition opening_routines:=List.fold_left add_arena_routine [strlit "scratch_mark";strlit "frame_mem_mark"] constructor_routines.
Lemma opening_routines_arenas {F}:@arena_env F opening_routines.
Proof. apply fold_arena_env;apply fold_arena_env;apply constructor_allocator_arenas. Qed.
Example frame_new_arenas_checked:arena_check opening_routines(function_body guestFn_frame_new)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem frame_new_keeps_arenas {F}:@arena_effect F (function_body guestFn_frame_new).
Proof. exact(arena_check_sound _ opening_routines_arenas _ frame_new_arenas_checked). Qed.
Theorem frame_open_tail_record_floor {F} (s t:state 64 F) child parent kind msg ret :
code s=guest_table ->guest_arenas s -> child_arena s child -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ scratchStart<=w2n rec.
Proof.
intros C (hp & f & high & (_ & Fb & Sb) & _ & _ & Floor & _) (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & Above & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
exists rec;split;[exact Cur|];rewrite Fp in Fb;injection Fb as <-;exact(N.le_trans _ _ _ Floor Above).
Qed.
End Qz61d.

Module Qz61e.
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
Fixpoint template_ceiling (limits:mlstring->option N) (p:template):option N:=
match p with
|literal n=>Some n |local k=>limits k
|plus l r=>match template_ceiling limits l,template_ceiling limits r with
|Some a,Some b=>Some(a+b)|_,_=>None end
|product l r=>match template_ceiling limits l,template_ceiling limits r with
|Some a,Some b=>Some(a*b)|_,_=>None end
|lower _ _=>None end.
Definition ceilings_hold {F} (s:state 64 F) limits:=forall k n w,
limits k=Some n ->has_word s k w -> w2n w<=n.
Lemma template_ceiling_sound {F} (s:state 64 F) limits:
ceilings_hold s limits ->forall pat n w,template_ceiling limits pat=Some n ->
eval s(expression pat)=Some(ValWord w) -> w2n w<=n.
Proof.
intros Holds pat;induction pat;intros bound w C E;cbn [template_ceiling] in C;try discriminate.
- injection C as <-;injection E as <-;rewrite w2n_n2w;apply N.Div0.mod_le.
- exact(Holds _ _ _ C E).
- destruct(template_ceiling limits pat1) as [a|] eqn:A;[|discriminate];
destruct(template_ceiling limits pat2) as [b|] eqn:B;[|discriminate];injection C as <-.
change(eval s (Op Add [expression pat1;expression pat2])=Some(ValWord w)) in E.
cbn [eval OPT_MMAP] in E;destruct(eval s(expression pat1)) as [[[x]| | ]|] eqn:X,
(eval s(expression pat2)) as [[[y]| | ]|] eqn:Y;try discriminate E.
change(Some(ValWord(x+(y+n2w 0))%w)=Some(ValWord w)) in E;injection E as <-.
rewrite(proj1 WORD_ADD_0);change(w2n(n2w(w2n x+w2n y):word 64)<=a+b).
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
- destruct(template_ceiling limits pat1) as [a|] eqn:A;[|discriminate];
destruct(template_ceiling limits pat2) as [b|] eqn:B;[|discriminate];injection C as <-.
change(eval s(Panop Mul [expression pat1;expression pat2])=Some(ValWord w)) in E.
cbn [eval OPT_MMAP] in E;destruct(eval s(expression pat1)) as [[[x]| | ]|] eqn:X,
(eval s(expression pat2)) as [[[y]| | ]|] eqn:Y;try discriminate E.
change(Some(ValWord(x*y)%w)=Some(ValWord w)) in E;injection E as <-.
change(w2n(n2w(w2n x*w2n y):word 64)<=a*b);rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.mul_le_mono;[exact(IHpat1 _ _ eq_refl eq_refl)|exact(IHpat2 _ _ eq_refl eq_refl)].
Qed.

Definition division_variables (k:mlstring):option(bool*N):=
if decide(k=strlit "q") then Some(true,216) else if decide(k=strlit "r") then Some(true,352)
else if decide(k=strlit "vn") then Some(true,144) else if decide(k=strlit "un") then Some(true,0)
else if decide(k=strlit "n") then Some(false,8)
else if existsb(fun x=>bool_decide(k=strlit x)) ["i";"j";"m"] then Some(false,16) else None.
Definition relative_bound (ws:N) (v:bool*N):=if fst v then ws+snd v else snd v.
Definition division_limits ws k:=option_map(relative_bound ws)(division_variables k).
Fixpoint relative_ceiling (p:template):option(bool*N):=match p with
|literal n=>Some(false,n)|local k=>division_variables k
|plus l r=>match relative_ceiling l,relative_ceiling r with
|Some(false,x),Some(b,y)|Some(b,x),Some(false,y)=>Some(b,x+y)|_,_=>None end
|product l r=>match relative_ceiling l,relative_ceiling r with
|Some(false,x),Some(false,y)=>Some(false,x*y)|_,_=>None end
|lower _ _=>None end.
Lemma relative_ceiling_sound p b n ws:relative_ceiling p=Some(b,n) ->
template_ceiling (division_limits ws)p=Some(relative_bound ws (b,n)).
Proof.
revert b n;induction p;intros flag cap H;cbn [relative_ceiling] in H;try discriminate.
- injection H as <- <-;reflexivity.
- cbn [template_ceiling];unfold division_limits;rewrite H;reflexivity.
- destruct(relative_ceiling p1) as [[[] x]|] eqn:X;try discriminate;
destruct(relative_ceiling p2) as [[[] y]|] eqn:Y;try discriminate;
injection H as <- <-;cbn [template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);
cbn [relative_bound fst snd];f_equal;lia.
- destruct(relative_ceiling p1) as [[[] x]|] eqn:X;try discriminate;
destruct(relative_ceiling p2) as [[[] y]|] eqn:Y;try discriminate;
injection H as <- <-;cbn [template_ceiling];rewrite(IHp1 _ _ eq_refl),(IHp2 _ _ eq_refl);reflexivity.
Qed.
Definition fits_workspace pat:=match relative_ceiling pat with
|Some(true,n)=>n+8<=?640|_=>false end.
Example division_addresses_fit:forallb fits_workspace division_destinations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma bounded_division_store {F} (s:state 64 F) ws pat dst:
ceilings_hold s (division_limits ws) ->List.In pat division_destinations ->
eval s(expression pat)=Some(ValWord dst) ->w2n dst+8<=ws+640.
Proof.
intros Bounds Member Addr;pose proof division_addresses_fit as Checked.
apply forallb_forall with (x:=pat) in Checked;[|exact Member].
unfold fits_workspace in Checked;destruct(relative_ceiling pat) as [[[] n]|] eqn:Cap;try discriminate.
apply N.leb_le in Checked.
pose proof(template_ceiling_sound s _ Bounds pat _ dst (relative_ceiling_sound _ _ _ ws Cap) Addr) as Hi.
cbn [relative_bound fst snd] in Hi;lia.
Qed.
End Qz61e.

Module Qz61f.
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
Import panProps.
Import Qz3a0 Qz42 Qzef Qz61e Qz18.
Definition lexical_env:=fmap mlstring shape.
Definition lexical_state {F} (G:lexical_env) (s:state 64 F):=forall k sh,
FLOOKUP G k=Some sh ->slot_shape s k=Some sh.
Lemma lexical_extend {F} G (s u:state 64 F) k v sh:lexical_state G s ->shape_of v=sh ->
lexical_state (G |+ (k,sh))(set_var k v (set_locals(locals s)u)).
Proof.
intros Env Shape x h;unfold slot_shape;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _) as [Eq|Ne];[intros [= <-];cbn;congruence|apply Env].
Qed.
Lemma lexical_after {F} G p (s t:state 64 F) r:lexical_state G s ->shape_checked p=true ->
evaluate(p,s)=(r,t) ->resumes r ->lexical_state G t.
Proof. intros Env Q E Ok k sh B;rewrite(shape_checked_sound k p Q _ _ _ E Ok);apply Env,B. Qed.

Definition typed_scalar (G:lexical_env) (e:exp 64):bool:=
if scalar_rhs e then true else match e with
|Var Local k=>match FLOOKUP G k with Some One=>true|_=>false end
|RField i (Var Local k)=>match FLOOKUP G k with Some(Comb[One;One])=>i<?2|_=>false end
|_=>false end.
Lemma typed_scalar_sound {F} G e (s:state 64 F) v:lexical_state G s ->typed_scalar G e=true ->
eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros Env;unfold typed_scalar;destruct(scalar_rhs e) eqn:Pure;[intros _;apply scalar_rhs_value,Pure|].
destruct e;try discriminate.
- destruct v0;try discriminate;destruct(FLOOKUP G m) as [sh|] eqn:K;try discriminate;destruct sh;try discriminate.
intros _ E;specialize(Env _ _ K);unfold slot_shape in Env;change(FLOOKUP(locals s)m=Some v) in E;rewrite E in Env;injection Env as S;apply shaped_one,S.
- destruct e;try discriminate;destruct v0;try discriminate;destruct(FLOOKUP G m) as [sh|] eqn:K;try discriminate.
destruct sh as [|xs| ];try discriminate;destruct xs as [|x xs];try discriminate;destruct x;try discriminate;destruct xs as [|y xs];try discriminate;destruct y;try discriminate;destruct xs;try discriminate.
intros Small E;apply N.ltb_lt in Small;specialize(Env _ _ K);unfold slot_shape in Env.
destruct(FLOOKUP(locals s)m) as [v0|] eqn:V;[|discriminate];injection Env as Shape.
destruct(shaped_pair _ Shape) as (a & b & ->).
cbn [eval] in E;rewrite V in E;assert(n=0 \/ n=1) by lia;destruct H as [->| ->];injection E as <-;eauto.
Qed.

Fixpoint typed_writes (G:lexical_env) (p:prog 64):bool:=
if arithmetic_body(arithmetic_function 4)p then true else match p with
|Store a e=>typed_scalar G e && division_write a e
|Seq a b=>shape_checked a && typed_writes G a && typed_writes G b
|If _ a b=>typed_writes G a && typed_writes G b
|While _ b=>shape_checked b && typed_writes G b
|Dec k sh _ b=>typed_writes (G |+ (k,sh)) b
|DecCall k sh f _ b=>arithmetic_function 4 f && typed_writes (G |+ (k,sh)) b
|_=>false end.
Example division_stores_typed:typed_writes FEMPTY (function_body guestFn_divmnu)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque function_body evaluate guest_table arithmetic_function arithmetic_body.
Section Soundness.
Context {F:Type} (root:prog 64) (start:state 64 F) (cell:word 64).
Definition typed_frame G p:=forall s t r,reached root start p s ->lexical_state G s ->
evaluate(p,s)=(r,t) ->memory t cell=memory s cell.
Lemma lexical_loop G test body:shape_checked body=true ->typed_frame G body ->typed_frame G (While test body).
Proof.
intros Fr Body s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t r Site Env E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s test) as [[[w]| | ]|] eqn:Gd;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Test;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Test;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:Clock;[injection E as <- <-;reflexivity|apply N.eqb_neq in Clock].
destruct(evaluate(body,dec_clock s)) as [o mid] eqn:H.
pose proof(Body (dec_clock s) mid o (reached_child _ _ _ _ _ _ Site (while_body_run _ _ _ _ Gd Nz Clock)) Env H) as Mem.
pose proof(evaluate_clock _ _ _ _ H) as Spent;change(clock mid<=clock s-1) in Spent.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
all:refine(eq_trans(IH (clock mid) ltac:(lia) mid eq_refl t r _ (lexical_after G body (dec_clock s) mid _ Env Fr H Logic.I) E) Mem);
eapply reached_child;[exact Site|eapply while_next_run;eassumption || auto].
Qed.
Hypothesis Code:code start=guest_table.
Hypothesis Region: forall pat e s dst,List.In pat division_destinations ->
reached root start (Store(expression pat)e) s ->eval s(expression pat)=Some(ValWord dst) ->cell<>dst.

Lemma typed_writes_sound p:forall G,typed_writes G p=true ->typed_frame G p.
Proof.
induction p;intros G Q.
all: cbn [typed_writes] in Q.
all:
match type of Q with context[if arithmetic_body _ ?cmd then _ else _] =>
destruct(arithmetic_body(arithmetic_function 4) cmd) eqn:Pure;
[intros st t r Site Env E;exact(f_equal(fun x=>fst x cell)(arithmetic_body_sound _ (@arithmetic_functions_sound F 4) _ Pure _ _ _ (path_code _ _ Code _ _ Site) E))|] end.
all: try lazymatch type of Q with false=true => discriminate Q end.
all: try match goal with |- typed_frame _ (While _ _) =>apply andb_true_iff in Q as (Fr & Ok);apply lexical_loop;[exact Fr|apply IHp,Ok] end.
all:intros st t r Site Env E;pose proof(path_code _ _ Code _ _ Site) as C;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|] eqn:V;[|injection E as <- <-;reflexivity].
destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-.
exact(IHp _ Q _ _ _ (reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ V S)) (lexical_extend G st st _ _ _ Env (eq_sym S)) B).
- apply andb_true_iff in Q as (Scalar & Addr);apply existsb_exists in Addr as (pat & Member & Match);apply matches_sound in Match;subst e.
destruct(eval st(expression pat)) as [[[dst]| | ]|] eqn:A;try solve[injection E as <- <-;reflexivity].
destruct(eval st e0) as [v|] eqn:V;[|injection E as <- <-;reflexivity].
destruct(typed_scalar_sound _ _ _ _ Env Scalar V) as (w & ->).
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct(classical_dec _) in E;injection E as <- <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);[exfalso;apply(Region pat e0 st dst Member Site A);congruence|reflexivity].
- apply andb_true_iff in Q as (First & Last);apply andb_true_iff in First as (Fr & Head).
destruct(evaluate(p1,st)) as [o u] eqn:H.
pose proof(IHp1 _ Head _ _ _ (reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) Env H) as Mem.
destruct o;[injection E as <- <-;exact Mem|].
rewrite(IHp2 _ Last _ _ _ (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ H)) (lexical_after G _ _ _ _ Env Fr H Logic.I) E);exact Mem.
- apply andb_true_iff in Q as (A & B);destruct(eval st e) as [[[w]| | ]|] eqn:H;try solve[injection E as <- <-;reflexivity].
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ p1 p2 _ _ H)) as R;destruct(negb _);[exact(IHp1 _ A _ _ _ R Env E)|exact(IHp2 _ B _ _ _ R Env E)].
- apply andb_true_iff in Q as (A & B);destruct(OPT_MMAP _ _) as [vs|] eqn:Args;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls rt) by (exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_)) as [o u] eqn:H.
pose proof(f_equal(fun x=>fst x cell)(arithmetic_functions_sound 4 _ A _ _ _ _ L (set_locals ls(dec_clock st)) u o C H)) as Mem.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
destruct(_ && _)%bool eqn:Shapes;[|injection E as <- <-;exact Mem].
apply andb_true_iff in Shapes as (S & T);apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:U;injection E as <- <-.
exact(eq_trans(IHp _ B _ _ _ (reached_child _ _ _ _ _ _ Site (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry H S T)) (lexical_extend G st u _ _ _ Env S) U) Mem).
Qed.
End Soundness.
Theorem typed_division_frame {F} (s t:state 64 F) ws cell r:
code s=guest_table ->ws+640<=w2n cell ->
(forall pat e u dst,List.In pat division_destinations ->
reached (function_body guestFn_divmnu) s (Store(expression pat)e) u ->
eval u(expression pat)=Some(ValWord dst) ->ceilings_hold u (division_limits ws)) ->
evaluate(function_body guestFn_divmnu,s)=(r,t) ->memory t cell=memory s cell.
Proof.
intros C Bound Loc Run.
eapply(typed_writes_sound _ _ _ C _ _ _ division_stores_typed _ _ _ (reached_root _ s) _ Run).
Unshelve.
- intros pat e u dst In R A;pose proof(bounded_division_store _ _ _ _ (Loc _ _ _ _ In R A) In A);intro Eq;subst;lia.
- intros key sh;rewrite FLOOKUP_EMPTY;discriminate.
Qed.
End Qz61f.

Module Qz620.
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
Section CheckedStores.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Fixpoint scalar_store_scope (known:lexical_env)(p:prog 64):bool:=match p with
|Seq a b=>shape_checked a && scalar_store_scope known a && scalar_store_scope known b
|If _ a b=>scalar_store_scope known a && scalar_store_scope known b
|Dec k sh _ b=>scalar_store_scope(known |+ (k,sh))b
|DecCall k sh f _ b=>allow f && scalar_store_scope(known |+ (k,sh))b
|Store a e=>negb(mark p) || typed_scalar known e
|_=>excludes_site mark allow p end.
Local Opaque evaluate guest_table.
Theorem scoped_stores_scalar {F} p:forall known,scalar_store_scope known p=true ->forall(s t:state 64 F) a e,
code s=guest_table ->lexical_state known s ->reached p s (Store a e)t ->mark(Store a e)=true ->
forall v,eval t e=Some v ->exists w,v=ValWord w.
Proof.
induction p;intros known Q st t addr rhs C Keys At W;
try solve[exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ C Q At);congruence];
destruct(reach_first _ _ _ _ At) as[(Eq & ->)|(a & u & Step & More)];try discriminate Eq;
cbn [scalar_store_scope] in Q;repeat rewrite andb_true_iff in Q.
- inversion Step;subst;eapply IHp;[exact Q|eapply child_code;eassumption|apply (lexical_extend _ st st);[exact Keys|reflexivity || (symmetry;assumption)]|exact More|exact W].
- injection Eq as -> ->;rewrite W in Q;intros v E;exact(typed_scalar_sound _ _ _ _ Keys Q E).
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
End CheckedStores.
End Qz620.

Module Qz621.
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
Definition dispatch_message_write (p:prog 64):=match p with
|Store(Op Add [Var Local m;Const i]) _ =>bool_decide(m=strlit "msg") &&
existsb(fun n=>bool_decide(i=n2w n))[104;112;120;168]
|_=>false end.
Definition dispatch_body:=function_body guestFn_prepare_dispatch.
Definition dispatch_tail:=match dispatch_body with Dec _ _ _ b=>b|_=>Skip end.
Example dispatch_reads_message:dispatch_body=Dec(strlit "msg") One (frame_slot 112) dispatch_tail.
Proof. reflexivity. Qed.
Definition dispatch_children:=Eval vm_compute in grow_preparation 12 (source_callees dispatch_body).
Definition dispatch_member f:=existsb(fun g=>bool_decide(f=g))dispatch_children.
Example dispatch_writer_exclusion:forallb(excluded_entry dispatch_message_write dispatch_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_stores_scoped:scoped_slot (strlit "msg") dispatch_message_write dispatch_member dispatch_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatch_tail.
Theorem dispatch_message_store_argument {F}(en s:state 64 F) ev msg q:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
reached dispatch_body en q s ->dispatch_message_write q=true ->has_word s(strlit "msg")msg.
Proof.
intros C E D Cell At Mark;rewrite dispatch_reads_message in At.
destruct(reach_first _ _ _ _ At) as[(<- & _)|(b & v & Step & Tail)];[discriminate Mark|].
inversion Step;subst;pose proof(frame_slot_read en ev 112 msg E D Cell) as Read.
match goal with H:eval en _=Some _ |- _=>rewrite Read in H;injection H as <- end.
unfold has_word;rewrite(scoped_slot_sound (strlit "msg") dispatch_message_write dispatch_member dispatch_writer_exclusion
dispatch_tail dispatch_stores_scoped (set_var(strlit "msg")(ValWord msg)en) s q C Tail Mark).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qz620.
Import Parameters.
Example dispatch_message_shapes:scalar_store_scope dispatch_message_write dispatch_member FEMPTY dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma dispatch_message_offset a e:dispatch_message_write(Store a e)=true ->
exists i,List.In i [104;112;120;168] /\ a=increment (strlit "msg")(n2w i).
Proof.
intro Q;unfold dispatch_message_write in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Theorem dispatch_message_store_separate {F}(en s:state 64 F) ev msg addr a e dst value:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart -> scratchStart<=w2n addr ->
reached dispatch_body en(Store a e)s ->dispatch_message_write(Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some value ->misses_words addr dst(flatten value).
Proof.
intros C Ev D Cell Extent Floor At Mark Dest Value.
pose proof(dispatch_message_store_argument en s ev msg (Store a e) C Ev D Cell At Mark) as M.
destruct(scoped_stores_scalar dispatch_message_write dispatch_member dispatch_writer_exclusion dispatch_body
FEMPTY dispatch_message_shapes en s a e C ltac:(intros k sh Bad;discriminate Bad) At Mark value Value) as(w & ->).
destruct(dispatch_message_offset a e Mark) as(i & In & ->).
rewrite(increment_eval s _ msg _ M) in Dest;injection Dest as <-;split;[|exact Logic.I].
assert(B:i<=168) by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(unfold scratchStart in Extent;change (dimword 64) with 18446744073709551616;lia);lia.
Qed.
End Qz621.

Module Qz622.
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
Import alignment.
Import Qz17a Qz17b Qzfd Qz81 Qz44a.
Definition single_write_safe {F}(addr:word 64)(q:prog 64)(s:state 64 F):Prop:=match q with
|Store a e=>forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)
|StoreByte a _=>forall dst,eval s a=Some(ValWord dst) ->addr<>byte_align dst
|_=>True end.
Definition all_writes_safe {F} addr p(s:state 64 F):=forall q t,reached p s q t ->single_write_safe addr q t.
Lemma writes_safe_separate {F} addr p(s:state 64 F):all_writes_safe addr p s ->table_writes_separate p s addr.
Proof. intro Safe;split;[intros a e st dst v At;exact(Safe _ _ At dst v)|intros a e st dst At;exact(Safe _ _ At dst)]. Qed.
Lemma safe_write_seq {F} addr p q(s:state 64 F):all_writes_safe addr p s ->
(forall u,evaluate(p,s)=(None,u) ->all_writes_safe addr q u) ->all_writes_safe addr(Seq p q)s.
Proof.
intros L R z t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;[exact(L _ _ More)|eapply R;eassumption].
Qed.
Lemma safe_write_if {F} addr g p q(s:state 64 F):all_writes_safe addr p s ->
all_writes_safe addr q s ->all_writes_safe addr(If g p q)s.
Proof.
intros L R z t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Logic.I|].
inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[exact(L _ _ More)|exact(R _ _ More)].
Qed.
Lemma safe_simple_write {F} addr p(s:state 64 F):single_write_safe addr p s ->
(forall q t,~child_run p s q t) ->all_writes_safe addr p s.
Proof. intros Safe Stop q t At;destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Step & More)];[exact Safe|exfalso;exact(Stop _ _ Step)]. Qed.
Theorem reached_copy_block {F} d p:copy_block d p ->forall(s:state 64 F) dst x size addr,
has_word s(strlit "dst")dst ->has_word s(strlit "i")(n2w x) ->x+d<=size ->
w2n dst+size<=dimword 64 -> w2n dst+size<=w2n addr ->all_writes_safe addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(copy_address_eval s dst x k D X) as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by(rewrite frame_slot_offset by lia;lia).
apply safe_write_seq.
+ apply safe_simple_write;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn [copy_store single_write_safe].
* intros v V;rewrite A in V;injection V as <-;intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8) in Eq;lia.
* intros v val V Read;rewrite A in V;injection V as <-.
cbn [eval] in Read;destruct(eval s src) as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn [mem_load_f] in Read;destruct(classical_dec _) in Read;try discriminate Read.
destruct(is_wf_shape (structs s) One) in Read;try discriminate Read;injection Read as <-.
split;[intro Eq;apply(f_equal w2n) in Eq;lia|exact Logic.I].
+ intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(byte_write_range _ _ _ _ _ _ _ A Inside Put))|exact(proj1(store_keeps_bindings _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold has_word;rewrite L;assumption.
Qed.
End Qz622.

Module Qz623.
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
Import alignment.
Import Qz17a Qz17b Qzfd Qz81 Qz44a.
Import Qz622.
Definition copy_write_prefix {F} dst size addr p := @copy_prefix F dst size p /\
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr p s.
Lemma copy_loop_footprint {F} dst size addr full d p:
copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->w2n dst+size<=w2n addr ->
@copy_write_prefix F dst size addr (While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply copy_loop_no_return,Ordinary|exact(copy_loop_segment dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s (x & Bound & Cur & D);remember(size-x) as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH] using(well_founded_induction N.lt_wf_0);intros x -> s Bound Cur D q t At.
destruct(reach_first _ _ _ _ At) as[(<- & <-)|(a & u & Edge & More)];[exact Logic.I|].
pose proof(chunk_guard_eval s _ _ d full x size Cur Bound Fits Unit) as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as <-;contradiction]. }
inversion Edge;subst.
- eapply(reached_copy_block d _ Shape (dec_clock s) dst x size addr D (proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue |- _=>
assert(Done:evaluate(p,dec_clock s)=(None,mid)) by(destruct A as[->| ->];[exact B|pose proof(stores_finish p (dec_clock s) Ordinary) as Bad;rewrite B in Bad;contradiction]) end.
assert(Next:x+d<=size) by(eapply Go;eassumption).
destruct Cur as(I & Narg).
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as NI;rewrite Done in NI;cbn [effect_post] in NI;rewrite word_add_n2w in NI.
pose proof(counter_effect_sound _ _ _ Out (dec_clock s) _ D) as ND;rewrite Done in ND;cbn [effect_post] in ND;rewrite(proj1 WORD_ADD_0) in ND.
pose proof(counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as NN;rewrite Done in NN;cbn [effect_post] in NN;rewrite(proj1 WORD_ADD_0) in NN.
exact(IH(size-(x+d)) ltac:(lia) (x+d) eq_refl u Next (conj NI NN) ND _ _ More).
Qed.
Lemma copy_write_seq {F} dst size addr p q:@copy_write_prefix F dst size addr p -> @copy_write_prefix F dst size addr q ->
@copy_write_prefix F dst size addr(Seq p q).
Proof.
intros(P & L)(Q & R);split;[exact(copy_prefix_seq _ _ _ _ P Q)|].
intros s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma copy_write_if {F} dst size addr g p:@copy_write_prefix F dst size addr p -> @copy_write_prefix F dst size addr(If g p Skip).
Proof.
intros(P & S);split;[exact(copy_prefix_if _ _ _ _ P)|].
intros s Cur;apply safe_write_if;[exact(S s Cur)|apply safe_simple_write;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma copy_write_tail {F} dst size addr p q:@copy_write_prefix F dst size addr p ->
(forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr q s) ->
forall s:state 64 F,copy_cursor s dst size ->all_writes_safe addr(Seq p q)s.
Proof. intros(P & L) R s Cur;apply safe_write_seq;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem memcpy_reached_writes {F}(s:state 64 F) dst size addr:
has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n addr ->table_writes_separate(function_body guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Beyond;assert(Room:w2n dst+size<=dimword 64) by(pose proof(w2n_lt addr);lia).
apply writes_safe_separate;intros q t At;destruct(reach_first _ _ _ _ At) as [(<- & <-)|(p & u & Edge & More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with (scan_program (strlit "i")(strlit "n") memcpy_parts) in Edge end.
unfold scan_program in Edge;inversion Edge;subst.
match goal with H:eval s (Const _)=Some _ |- _=>injection H as <- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(C:copy_cursor en dst size) by(exists 0;split;[lia|];unfold cursor,en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,copy_cursor st dst size ->all_writes_safe addr cmd st) by exact(Safe en C q t More) end.
apply(copy_write_tail dst size addr).
2:{ apply copy_write_tail;[|apply copy_write_tail;[|intros st _;apply safe_simple_write;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first [apply(copy_loop_footprint dst size addr true 8)|apply(copy_loop_footprint dst size addr false 1)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room|exact Beyond]. }
apply copy_write_if,copy_write_seq.
all:first [apply(copy_loop_footprint dst size addr true 32)|apply(copy_loop_footprint dst size addr true 8)];
[cbv beta iota zeta delta [byte_block word_block wide_block last_byte memcpy_parts recover_scan guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Qz623.

Module Qz624.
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
Import Qz389.
Definition workspace_key:=strlit "u256_ws".
Definition workspace_start:=discard "u256_ws_init" [].
Definition after_workspace:=match after_sponge_startup with Seq _ (Seq _ (Seq _ q))=>q|_=>Skip end.
Example workspace_path:
after_sponge_startup=Seq(discard "ssz_init" [])(Seq(discard "mpt_init" [])(Seq workspace_start after_workspace)).
Proof. reflexivity. Qed.
Definition post_workspace_function f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "u256_ws_init")).
Example workspace_table_checked:List.forallb(entry_ok workspace_key post_workspace_function)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_suffix_checked:keeps_key workspace_key post_workspace_function after_workspace=true.
Proof. vm_compute;reflexivity. Qed.
Lemma stable_workspace {F} (s u:state 64 F) p:
code s=guest_table -> reached after_workspace s p u ->
FLOOKUP(globals u)workspace_key=FLOOKUP(globals s)workspace_key.
Proof. intros C R;apply(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C workspace_suffix_checked R)). Qed.
Theorem install_workspace {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
evaluate(workspace_start,s)=(None,t) ->
let frontier:=heap_next hp(n2w 640) in
w2n hp+640<=w2n frontier /\w2n frontier<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord frontier) /\
forall p u,reached after_workspace t p u ->FLOOKUP(globals u)workspace_key=Some(ValWord hp).
Proof.
intros C Hp Hi Zero E frontier;pose proof(evaluate_code_invariant _ _ _ _ E) as Ct.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & last & _ & L & Run & _ & ->).
assert(D:FLOOKUP guest_table(strlit "u256_ws_init")=Some([],(function_body guestFn_u256_ws_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st) in * end.
change(evaluate(Seq(If (Cmp asm.Equal (Var Global workspace_key)(Const(n2w 0))) (allocate_global_bytes workspace_key 640) Skip)(panLang.Return(Const(n2w 0))),child)=(Some(panSem.Return rv),last)) in Run.
destruct(returning_sequence (If (Cmp asm.Equal (Var Global workspace_key)(Const(n2w 0))) (allocate_global_bytes workspace_key 640) Skip) _ child last rv eq_refl Run) as (mid & Guard & Ret).
rewrite evaluate_eqn in Guard;cbn [evaluate_body eval extra.OPT_MMAP] in Guard.
change(FLOOKUP(globals child)workspace_key=Some(ValWord(n2w 0))) in Zero.
rewrite Zero in Guard.
change(evaluate(allocate_global_bytes workspace_key 640,child)=(None,mid)) in Guard.
destruct(allocate_global_layout child mid _ 640 hp C Hp Hi eq_refl Guard) as (Room & Limit & _ & G).
destruct(encoding_return mid last (Const(n2w 0))(n2w 0) rv eq_refl Ret) as (-> & ->).
split;[exact Room|split;[exact Limit|split]].
- change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord frontier));rewrite G,!FLOOKUP_UPDATE;reflexivity.
- intros p u R;rewrite(stable_workspace _ _ _ (eq_trans Ct C) R).
change(FLOOKUP(globals mid)workspace_key=Some(ValWord hp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz624.

Module Qz625.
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
Import Qz389.
Import SourceSemantics.
Import Qz624 Qz44f.
Fixpoint declared_literal key (expected:word 64) (prior:bool) (ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name expr::tail=>declared_literal key expected (if decide(key=name) then
match expr with Const w=>bool_decide(w=expected)|_=>false end else prior) tail
|_::tail=>declared_literal key expected prior tail end.
Lemma declared_literal_sound {F} key expected ds (s t:state 64 F) prior:
(prior=true ->FLOOKUP(globals s)key=Some(ValWord expected)) ->
evaluate_decls s ds=Some t ->declared_literal key expected prior ds=true ->
FLOOKUP(globals t)key=Some(ValWord expected).
Proof.
revert s prior;induction ds as [|d ds IH];intros s prior Before E Quote.
- injection E as <-;exact(Before Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn [declared_literal] in Quote;
try solve [destruct(andb _ _) in E;[refine(IH _ _ _ E Quote);exact Before|discriminate E]|exact(IH s prior Before E Quote)].
destruct(eval _ _) as [v|] eqn:V in E;[|discriminate E].
destruct(bool_decide _) in E;[|discriminate E];refine(IH _ _ _ E Quote).
cbn [set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _) as [Eq|Ne].
+ subst;destruct e;try discriminate;intro Same;apply bool_decide_spec in Same;subst;injection V as <-;destruct(decide _);congruence.
+ intro P;destruct(decide _);[congruence|apply Before,P].
Qed.
Lemma declared_workspace_zero {F} (s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)workspace_key=Some(ValWord(n2w 0)).
Proof. intro E;apply(declared_literal_sound workspace_key (n2w 0) guestAst s t false);[discriminate|exact E|vm_compute;reflexivity]. Qed.

Definition before_workspace:=Seq sha_start(Seq sponge_start(Seq(discard "ssz_init" [])(discard "mpt_init" []))).
Lemma before_workspace_arenas {F}:@arena_effect F before_workspace.
Proof. apply(arena_check_sound entry_arenas entry_arena_checked);vm_compute;reflexivity. Qed.
Lemma startup_preserves_workspace {F} p (s t:state 64 F):
code s=guest_table ->keeps_key workspace_key post_workspace_function p=true ->
evaluate(p,s)=(None,t) -> FLOOKUP(globals t)workspace_key=FLOOKUP(globals s)workspace_key.
Proof. intros C Q E;exact(run_keeps_key _ _ workspace_table_checked (p,s) C Q _ _ E). Qed.
Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
End Qz625.

Module Qz626.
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


Import Qz17c Qz2f2.
Import Qz319 Qz31a.
Import Qz456 Qze3.
Definition compound_cmd(p:prog 64):bool:=match p with
|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|DecCall _ _ _ _ _=>true|_=>false end.
Section GlobalChecks.
Context {F:Type} (keys:list mlstring)(valid:fmap mlstring(panSem.v 64)->Prop).
Hypothesis agrees:forall g h,(forall k,List.In k keys ->FLOOKUP h k=FLOOKUP g k) ->valid g ->valid h.
Context (root:prog 64)(start:state 64 F).
Hypothesis Code:code start=guest_table.
Hypothesis sites:forall p s,reached root start p s ->compound_cmd p=false ->
local_global_check keys p \/global_post valid 0 p s.
Local Opaque evaluate guest_table.
Lemma global_site_post(x:prog 64*state 64 F):reached root start(fst x)(snd x) ->global_post valid 0(fst x)(snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd];intro At.
pose proof(path_code _ _ Code _ _ At) as C.
assert(Children:global_child_posts valid 0 p s).
{ intros q u Edge;exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ At Edge)). }
destruct(compound_cmd p) eqn:Compound.
2:{ destruct(sites p s At Compound)as[Safe|Done];[exact(global_step_post keys valid agrees 0 p s C Safe Children)|exact Done]. }
destruct p;try discriminate Compound;try solve[apply global_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

Theorem global_at_sites:valid(globals start) ->forall p s,reached root start p s ->valid(globals s).
Proof.
intros Initial p s R;induction R;[exact Initial|].
assert(Post:forall q u,child_run p s q u ->global_post valid 0 q u).
{ intros a st Edge;exact(global_site_post(a,st)(reached_child _ _ _ _ _ _ R Edge)). }
destruct H;try exact IHR.
- exact(Post _ _ (seq_left_run _ _ _) _ _ H Logic.I (N.le_0_l _) IHR).
- exact(Post _ _ (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _) IHR).
- exact(Post _ _ (called_run _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) IHR).
- exact(Post _ _ (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) IHR).
Qed.
End GlobalChecks.
End Qz626.

Module Qz627.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz3 Qz318 Qz61c.

Definition merge_members:=
Eval vm_compute in grow_preparation 25 [strlit "merge_tx_into_block"].
Definition merge_name f:=existsb(fun member=>bool_decide(f=member))merge_members.
Import finite_map alist.
Import panSem.
Import Qz5 Qze1 Qz81 Qz32a.

Definition merge_store (p:prog 64):bool:=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Definition merge_writers:=map strlit ["memcpy";"htab_new";"htab_new_node";"htab_new_leaf";"htab_new_internal";"htab_grow";"htab_set"].
Definition listed_merge_writer f:=existsb(fun name=>bool_decide(f=name))merge_writers.






Definition merge_decl_checked (d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
negb(merge_name(fst d)) || listed_merge_writer(fst d) ||
match collect_decl merge_store d with []=>true|_=>false end.






Local Opaque guest_table evaluate.


Example merge_root_decl:FLOOKUP guest_table(strlit "merge_tx_into_block")=Some([],(function_body guestFn_merge_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).




Local Opaque merge_name listed_merge_writer merge_decl_checked FLOOKUP FUPDATE_LIST.


Local Transparent guest_table.
End Qz627.

Module Qz628.
Import Base.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz173 Qz8f Qzdf Qzde Qz5ff.
Local Opaque evaluate guest_table.

Definition builder_incorporation_call:prog 64:=panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[].
Definition merge_incorporation_call:prog 64:=panLang.Call(Some(None,None))(strlit "merge_tx_into_block")[].
Example incorporation_body_exact:
function_body guestFn_incorporate_tx_into_block=
Seq builder_incorporation_call (Seq merge_incorporation_call (panLang.Return(panLang.Const(words.n2w 0)))).
Proof. reflexivity. Qed.
Example incorporated_lookup:FLOOKUP guest_table (strlit "incorporate_tx_into_block")=
Some([],(function_body guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz628.

Module Qz629.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz17b Qz17a Qz378 Qz318 Qz61c Qz627 Qz628 Qz5ff Qze3.

Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition table_readers := Eval vm_compute in
grow_preparation 10 [strlit "htab_item";strlit "htab_get";strlit "alloc"].
Definition table_reader f := existsb (fun reader => bool_decide (f = reader)) table_readers.
Example table_readers_closed :
forallb (excluded_entry merge_store table_reader) (functions guestAst) = true.
Proof. vm_compute; reflexivity. Qed.
Example table_reader_effects :
(checked_writes (function_body guestFn_htab_item), checked_writes (function_body guestFn_htab_get)) =
(true,true).
Proof. vm_compute; reflexivity. Qed.

Lemma read_table_keeps_cell {F} p (s t : state 64 F) r a :
code s = guest_table -> excludes_site merge_store table_reader p = true ->
checked_writes p = true -> evaluate (p,s) = (r,t) -> memory t a = memory s a.
Proof.
intros Code Excludes Checked Run.
assert (Layout : table_writes_separate p s a).
{ split; intros address value state dst; [intros v Reach|intro Reach];
pose proof (excluded_reach merge_store table_reader table_readers_closed
p s _ state Code Excludes Reach) as Impossible; discriminate. }
exact (run_memory_cell p s a Code Layout (p,s) (reached_root _ _) Checked r t Run).
Qed.









Local Opaque guest_table evaluate.

Lemma merge_table_lookup name vs ps body sh p ls rt :
FLOOKUP guest_table (strlit name) = Some (ps,(body,sh)) ->
lookup_code guest_table (strlit name) (vs : list (panSem.v 64)) = Some (p,(ls,rt)) ->
p = body.
Proof.
intros Decl Lookup. unfold lookup_code in Lookup. rewrite Decl in Lookup.
destruct (_ && _)%bool in Lookup; congruence.
Qed.

Ltac lookup_merge_table_body lookup concrete :=
lazymatch type of lookup with
| lookup_code guest_table (strlit ?name) ?vs = Some (?p,(?ls,?rt)) =>
let declared := fresh "Declared" in
let equality := fresh "Body" in
assert (declared : exists ps sh, FLOOKUP guest_table (strlit name) = Some (ps,(concrete,sh)))
by (vm_compute; do 2 eexists; reflexivity);
destruct declared as (ps & sh & declared);
pose proof (merge_table_lookup name vs ps concrete sh p ls rt declared lookup) as equality;
subst p
end.

(** The merge and its union loop combine only two writing table summaries.
    Each summary can carry an assertion through growth and table insertion. *)
End Qz629.

Module Qz62a.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz67 Qz40 Qz2ef Qz4f Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma allocated_returning_binding {F} key sh args tail (s t:state 64 F) ret:
code s=guest_table ->evaluate(DecCall key sh (strlit "alloc") args tail,s)=(Some(panSem.Return ret),t) ->
exists base size (allocated final:state 64 F),
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) /\
(w2n base<=w2n heap_limit ->w2n base+w2n size<=w2n(heap_next base size)) /\
w2n(heap_next base size)<=w2n heap_limit /\
memory allocated=memory s /\code allocated=guest_table /\
globals allocated=globals s |+ (strlit "heap_ptr",ValWord(heap_next base size)) /\
extra.OPT_MMAP(eval s)args=Some[ValWord size] /\
evaluate(tail,set_var key (ValWord base)(set_locals(locals s)allocated))=(Some(panSem.Return ret),final) /\
t=leave_local s final key.
Proof.
intros C Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & body & ls & rt & r & mid & fin & Args & Look & Alloc & Tail & Exit).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (size & -> & N & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as B.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) mid size r C N Alloc) as (base & H & Reserve & Limit & -> & Mem & Globals).
exists base,size,mid,fin;repeat split;try assumption;exact(eq_trans B C).
Qed.

Definition fresh_list_fields:=match function_body guestFn_lst_new with
|DecCall _ _ _ _ (DecCall _ _ _ _ tail)=>tail
|_=>panLang.Skip end.
Definition fresh_list_size:=Panop Mul[Var Local(strlit "esz");Var Local(strlit "cap")]:exp 64.
Example fresh_list_syntax:
function_body guestFn_lst_new=
DecCall (strlit "l") One (strlit "alloc") [panLang.Const(n2w 24)]
(DecCall (strlit "p") One (strlit "alloc") [fresh_list_size] fresh_list_fields).
Proof. reflexivity. Qed.
Example fresh_list_fields_checked:init_fields (strlit "l") [strlit "p";strlit "cap"] 24 fresh_list_fields=true.
Proof. vm_compute;reflexivity. Qed.

Theorem fresh_list_frames_heap {F} (s t:state 64 F) hp cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_lst_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Cap Run Owned Saved.
rewrite fresh_list_syntax in Run.
destruct(allocated_returning_binding _ _ _ _ _ _ _ C Run)
as (header & bytes & init & fin & H & Room & Hi & Mem & Code & G & Arg & Tail & ->).
rewrite Heap in H;injection H as Same;subst header.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes]) in Arg;injection Arg as Same;subst bytes.
specialize(Room Limit);change(w2n(n2w 24:word 64)) with 24 in Room.
set(body:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)init)) in *.
destruct(allocated_returning_binding _ _ _ _ body fin ret Code Tail)
as (buffer & len & u & v & Hp & R & Top & M & Cu & Gu & A & Fields & ->).
set(fields:=set_var(strlit "p")(ValWord buffer)(set_locals(locals body)u)) in *.
assert(L:has_word fields(strlit "l")hp).
{ unfold fields,body,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(S:scalar_bindings [strlit "p";strlit "cap"] fields).
{ intros key [<-|[<-|[]]];unfold fields,body;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
[exists(panSem.Word buffer);reflexivity|exists(panSem.Word cap);exact Cap]. }
assert(Fit:w2n hp+24<=dimword 64) by(pose proof(w2n_lt heap_limit);lia).
destruct(init_fields_effect (strlit "l") [strlit "p";strlit "cap"] 24 fresh_list_fields
fresh_list_fields_checked fields v hp ret L S Fit Fields) as (_ & _ & Except).
change(holds frame(memory v)).
apply(frame_below frame hp (memory s) (memory v));[|exact Owned|exact Saved].
intros a Below;rewrite(Except a ltac:(left;lia)).
unfold fields;change(memory u a=memory s a);rewrite M;unfold body;change(memory init a=memory s a);now rewrite Mem.
Qed.
End Qz62a.

Module Qz62b.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz67 Qz40 Qz2ef Qz4f Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz62a Qzef Qz4d Qzde Qzdf Qza1 Qz8f Qz3bc Qz414 Qz9d.
Import Parameters.

Definition fresh_header_tail {F} (header:mlstring) size names p:=
forall (s t:state 64 F) base hp ret frame,
code s=guest_table ->has_word s header base ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
owned_below frame base ->holds frame(memory s) ->holds frame(memory t).

Lemma scalar_local_put {F} names key (s:state 64 F) w:
scalar_bindings names s ->scalar_bindings(key::names)(set_var key(ValWord w)s).
Proof.
intros Old k In;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=k)) as [->|Different].
- exists(panSem.Word w);reflexivity.
- destruct In as [Same|In];[contradiction|exact(Old k In)].
Qed.
Lemma header_local_put {F} header key (s:state 64 F) base val:
key<>header ->has_word s header base ->has_word(set_var key val s)header base.
Proof.
intros Diff V;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=header));congruence.
Qed.
Lemma returned_scalar_declaration {F} key e p (s t:state 64 F) ret:
evaluate(Dec key One e p,s)=(Some(panSem.Return ret),t) ->
exists w u,evaluate(p,set_var key(ValWord w)s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e) as [v|];[|discriminate].
destruct(bool_decide _) eqn:Shape;[|discriminate];apply bool_decide_spec in Shape.
destruct(shaped_one v(eq_sym Shape)) as [w ->].
destruct(evaluate(p,_)) as [r u] eqn:B;intros [= -> <-];exists w,u;split;[exact B|reflexivity].
Qed.
Lemma fresh_tail_decl {F} header size names key e p:
key<>header ->@fresh_header_tail F header size (key::names) p ->
@fresh_header_tail F header size names (Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(returned_scalar_declaration _ _ _ _ _ _ Run) as(w & u & Tail & Mem);rewrite Mem.
apply(Next (set_var key(ValWord w)s) u base hp ret frame C
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars) Hp Floor Limit Tail Below Saved).
Qed.
Lemma fresh_tail_alloc {F} header size names key args p:
key<>header ->@fresh_header_tail F header size (key::names) p ->
@fresh_header_tail F header size names (DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run) as (fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc) in *;set(entry:=set_var key(ValWord hp)v) in *.
change(holds frame(memory u)).
apply(Next entry u base (heap_next hp bytes) ret frame Ca
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma fresh_tail_store {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@fresh_header_tail F header size names p ->
@fresh_header_tail F header size names (Seq (Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(scalar_value _ _ _ Scalar Names) as (v & V).
assert(A:eval s (Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w)) by exact(increment_eval s header base off Ptr).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (Store(Op Add[Var Local header;Const off])e) eq_refl) Run)
as (u & Store & Tail).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord flatten mem_stores] in Store;unfold mem_store in Store.
destruct(classical_dec _) in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE (base+off)%w v (memory s))s) in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _ ) as [Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt heap_limit);lia].
Qed.
Lemma fresh_tail_return {F} header size names e:@fresh_header_tail F header size names (panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma fresh_tail_clamp {F} header size names key g (constant:word 64) p:
key<>header ->@fresh_header_tail F header size names p ->
@fresh_header_tail F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as [[[w]| | ]|];try discriminate Run.
destruct(negb _) in Run.
- rewrite(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct(is_valid_value _ _ _ _) in Run;[|discriminate].
assert(Scalars:scalar_bindings names(set_var key(ValWord constant)s)).
{ intros k In;apply(scalar_local_put names key s constant Names k);right;exact In. }
exact(Next (set_var key(ValWord constant)s)t base hp ret frame C
(header_local_put _ _ _ _ _ Diff Ptr) Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip) in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.




Lemma fresh_header_constructor {F} header names bytes tail (s t:state 64 F) hp ret frame:
@fresh_header_tail F header (w2n bytes) names tail ->
code s=guest_table ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run)
as (base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size]) in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid) in *;set(entry:=set_var header(ValWord hp)v) in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp (heap_next hp bytes) ret frame Code);try assumption.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(scalar_local_put names header v hp Names k);right;exact In.
- unfold entry,v;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
End Qz62b.

Module Qz62c.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz67 Qz40 Qz2ef Qz4f Qz378.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz62a Qzef Qz4d Qzde Qzdf Qza1 Qz8f Qz3bc Qz414 Qz9d.
Import Parameters.

Import Qz62b.

Definition table_header_bytes:=match function_body guestFn_htab_new with
|DecCall _ _ _ [panLang.Const n] _=>n
|_=>n2w 0 end.
Definition fresh_table_fields:=match function_body guestFn_htab_new with
|DecCall _ _ _ _ q=>q
|_=>panLang.Skip end.
Example new_table_entry:
function_body guestFn_htab_new=DecCall(strlit "t")One(strlit "alloc")[panLang.Const table_header_bytes]fresh_table_fields.
Proof. reflexivity. Qed.

Lemma new_table_fields_frame {F}:
@fresh_header_tail F (strlit "t") (w2n table_header_bytes)[strlit "key_len";strlit "cap"] fresh_table_fields.
Proof.
cbv [fresh_table_fields function_body guestFn_htab_new body].
repeat first[solve[apply fresh_tail_return]|
apply fresh_tail_clamp;[discriminate|]|
apply fresh_tail_decl;[discriminate|]|
apply fresh_tail_alloc;[discriminate|]|
apply fresh_tail_store;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem fresh_table_frames_heap {F} (s t:state 64 F) hp key_len cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "key_len")key_len ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
owned_below frame hp ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(fresh_header_constructor (strlit "t") [strlit "key_len";strlit "cap"] table_header_bytes fresh_table_fields s t hp ret frame
new_table_fields_frame C);try assumption.
intros k [<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End Qz62c.

Module Qz62d.
Import Base.
Import words.
Import panSem.
Import Qz378 Qzd4 Qz4a.
Open Scope N_scope.

Definition saved_arena_packet (out scratch frame:word 64):heap_assertion:=
separating_conjunction (word_points_to(out+n2w 80)%w (Word scratch))
(word_points_to(out+n2w 88)%w (Word frame)).

Lemma saved_arena_packet_exact {F} (s:state 64 F) out scratch frame:
w2n out+96<=dimword 64 ->
holds(saved_arena_packet out scratch frame)(memory s) <->
gas_cell s out 80=Word scratch /\gas_cell s out 88=Word frame.
Proof.
intro Fit;cbn [saved_arena_packet separating_conjunction word_points_to holds cells];split;[tauto|].
intros [Scratch Frame];split;[|exact(conj Scratch Frame)].
intros a L R;rewrite L in R;apply(f_equal w2n) in R;rewrite !frame_slot_offset in R by lia;lia.
Qed.

Lemma saved_arena_packet_owned_below out scratch frame frontier:
w2n out+96<=w2n frontier ->owned_below(saved_arena_packet out scratch frame)frontier.
Proof.
intros Fits a In;cbn [saved_arena_packet separating_conjunction word_points_to cells] in In.
destruct In as [->| ->];rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
Qed.
End Qz62d.

Module Qz62e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma output_caller_floor {F} tail (caller s:state 64 F) p low:
code caller=guest_table ->output_tail_floor_check tail=true ->
pointer_property(above_floor low)caller ->reached tail caller p s ->
output_retention_observer p=true ->pointer_property(above_floor low)s.
Proof.
intros C Q Init At Observe;unfold output_tail_floor_check in Q.
apply Bool.andb_true_iff in Q as [Q NoInit];apply Bool.andb_true_iff in Q as[Marks Pure].
refine(runtime_heap_floor tail caller low C _ output_retention_observer
(proj2 output_retention_observer_checked) Marks Pure Init p s At Observe).
intros sub u args Site Here.
pose proof(excluded_reach _ _ (proj1(proj2 output_floor_checks)) _ _ _ _ C NoInit Site) as Absent.
destruct sub;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Lemma system_parent_tracks_output flag:output_flow flag system_copy_then_pair=true ->flag=true.
Proof. destruct flag;[reflexivity|vm_compute;discriminate]. Qed.

Theorem retained_system_mark_cells {F} (start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(scratch_restore system_pair)s ->
unpaired_releases_from Qz1e.entry_call start (clock s+1) ->
saved_pair_words Qz1e.entry_call start (clock s+1) ->
exists before out entry returned,
reached Qz1e.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
clock before<=clock returned /\
reached Qz1e.entry_call start system_copy_then_pair before /\
reached Qz1e.entry_call start system_return_copy before /\
evaluate(system_return_copy,before)=(None,s) /\
has_word before(strlit "out")out /\has_word s(strlit "out")out /\
(forall off,off=80 \/off=88 ->gas_cell s out off=gas_cell before out off).
Proof.
intros M B At Earlier Saved;pose proof(proj1 M) as C.
destruct(reached_system_retention start s C At) as (before & CopyAt & ParentAt & Copy & Slots).
destruct(output_trace_reached Qz1e.entry_call start C eq_refl eq_refl _ _ ParentAt) as (flag & Check & Trace).
destruct(Trace(system_parent_tracks_output flag Check)) as(out & entry & returned & tail & caller & Out & Entry & Return & Time & Code & Global & Conditions & Tail).
pose proof(evaluate_clock _ _ _ _ Copy) as ClockCopy.
pose proof(message_wrapper_consumes_clock _ _ _ Return) as ClockWrapper.
destruct(message_entry_arenas start entry (clock s+1) M B Earlier Saved Entry ltac:(lia))
as (hp & fp & sp & (Heap & _) & _ & High & _).
pose proof(message_buffer_allocated entry returned (ValWord out) (path_code _ _ C _ _ Entry) Return) as (base & Same & Hp & _).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:pointer_property(above_floor(w2n out+96))caller).
{ unfold pointer_property;rewrite Global.
exact(returned_message_heap_floor entry returned out (path_code _ _ C _ _ Entry) Heap High Return). }
assert(TailCopy:reached tail caller system_return_copy before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(output_caller_floor tail caller before system_return_copy (w2n out+96) Code Conditions Init TailCopy (proj1 output_retention_observer_checked))
as (floor & AtFloor & Lower & Upper).
exists before,out,entry,returned;repeat split;try assumption.
- unfold has_word;rewrite Slots;exact Out.
- exact(system_retention_protects_marks before s out floor (path_mapped _ _ _ _ M CopyAt) Out AtFloor Lower Upper Copy).
Qed.
End Qz62e.

Module Qz62f.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz5 Qz3 Qz1 Qz81 Qze1 Qze3 Qz18 Qz1e Qz31e Qz5ff Qz600 Qz5d5 Qz62a Qz62c Qz378 Qz62d.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Inductive fresh_constructor:=ListHeader|HashTableHeader|TrieBranch.
Definition fresh_constructor_body k:=function_body(match k with
|ListHeader=>guestFn_lst_new
|HashTableHeader=>guestFn_htab_new
|TrieBranch=>guestFn_node_new_branch end).
Definition fresh_constructor_scalars {F} k (s:state 64 F):=
match k with
|ListHeader=>exists cap,has_word s(strlit "cap")cap
|HashTableHeader=>exists keylen cap,has_word s(strlit "key_len")keylen /\has_word s(strlit "cap")cap
|TrieBranch=>True end.






Import Qz62e Qz331 Qz316 Qz330 Qzd4.




Import list.
Import Qzef Qz173.

Definition fresh_constructor_name k:=strlit(match k with
|ListHeader=>"lst_new"
|HashTableHeader=>"htab_new"
|TrieBranch=>"node_new_branch" end).

Lemma lookup_two_constructor_words (tab:fmap funname (list(varname*shape)*(prog 64*shape))) f key1 key2 expected ret
(args:list(panSem.v 64)) body ls sh:
key1<>key2 ->
FLOOKUP tab f=Some([(key1,One);(key2,One)],(expected,ret)) ->
lookup_code tab f args=Some(body,(ls,sh)) ->
body=expected /\exists a b,FLOOKUP ls key1=Some(ValWord a) /\FLOOKUP ls key2=Some(ValWord b).
Proof.
intros Diff D;unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros [= -> <- _];apply Bool.andb_true_iff in Check as[_ Shape];apply bool_decide_spec in Shape.
destruct args as [|v args];[inversion Shape|].
inversion Shape as[|x y xs ys V Tail];subst.
destruct args as [|u rest];[inversion Tail|].
inversion Tail as[|x y xs ys U End];subst;inversion End;subst.
destruct(shaped_one v(eq_sym V))as [a ->].
destruct(shaped_one u(eq_sym U))as [b ->].
split;[reflexivity|exists a,b;split];cbn [ZIP MAP List.map FUPDATE_LIST].
- change(FLOOKUP((FEMPTY |+ (key1,ValWord a)) |+ (key2,ValWord b)) key1=Some(ValWord a)).
rewrite !FLOOKUP_UPDATE;destruct(decide(key2=key1)),(decide(key1=key1));congruence.
- change(FLOOKUP((FEMPTY |+ (key1,ValWord a)) |+ (key2,ValWord b)) key2=Some(ValWord b)).
rewrite FLOOKUP_UPDATE;destruct(decide(key2=key2));congruence.
Qed.

Lemma fresh_constructor_entry {F} k (s:state 64 F) args p ls sh:
code s=guest_table ->Qz81.entry_call s(fresh_constructor_name k)args p ls sh ->
p=fresh_constructor_body k /\fresh_constructor_scalars k(set_locals ls(dec_clock s)).
Proof.
intros C (values & Eval & Look & Tick);rewrite C in Look;destruct k;cbn [fresh_constructor_name fresh_constructor_body] in Look|-*.
- assert(D:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One))) by(vm_compute;reflexivity).
destruct(lookup_two_constructor_words guest_table (strlit "lst_new") (strlit "esz") (strlit "cap")
(function_body guestFn_lst_new) One values p ls sh ltac:(discriminate) D Look) as [-> (esz & cap & A & B)].
exact(conj eq_refl (ex_intro _ cap B)).
- assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
destruct(lookup_two_constructor_words guest_table (strlit "htab_new") (strlit "key_len") (strlit "cap")
(function_body guestFn_htab_new) One values p ls sh ltac:(discriminate) D Look) as [-> (len & cap & A & B)].
exact(conj eq_refl (ex_intro _ len (ex_intro _ cap(conj A B)))).
- assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
rewrite <-C in Look.
exact(conj (mapped_body s (strlit "node_new_branch") values [] (function_body guestFn_node_new_branch) One p ls sh C D Look) Logic.I).
Qed.
End Qz62f.

Module Qz630.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz81.

Open Scope N_scope.
Local Opaque evaluate.

Lemma eval_exit_le {F} p (s : state 64 F) :
clock (snd (evaluate (p,s))) <= clock s.
Proof.
destruct (evaluate (p,s)) as [r t] eqn:Run. exact (evaluate_clock _ _ _ _ Run).
Qed.

Local Ltac resume_entry H :=
destruct H as (vs & Args & Lookup & Nonzero);
rewrite Args, Lookup, (proj2 (N.eqb_neq _ _) Nonzero), fix_clock_evaluate.

Local Ltac later_clock :=
lazymatch goal with
| |- clock (snd (evaluate (?p,?s))) <= ?bound =>
etransitivity; [apply (eval_exit_le p s)|cbn [snd clock set_var set_locals set_clock]; reflexivity]
end.

(** A reached child lies between its parent's entry and exit clocks. *)
Lemma child_exit_clock {F} p (s : state 64 F) q u :
child_run p s q u -> clock (snd (evaluate (p,s))) <= clock (snd (evaluate (q,u))).
Proof.
intros Edge. destruct Edge;
rewrite (evaluate_eqn _) at 1; cbn [evaluate_body]; try rewrite fix_clock_evaluate.
- rewrite H. rewrite (proj2 (bool_decide_spec _) H0).
change (set_var x val s) with (set_locals (locals s |+ (x,val)) s).
destruct (evaluate (p,set_locals (locals s |+ (x,val)) s)); reflexivity.
- destruct (evaluate (p,s)) as [[res|] next].
+ reflexivity.
+ apply (eval_exit_le q next).
- now rewrite H.
- rewrite H. cbn [ValWord]. now destruct (negb _).
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];
[destruct res|]; try reflexivity.
+ destruct (negb _); [reflexivity|].
destruct kind as [[[[k name]|] handler]|]; try reflexivity.
destruct (is_valid_value _ _ _ _); destruct k; reflexivity.
+ destruct kind as [[dst [[tag [key handler]]|]]|]; try reflexivity.
destruct (bool_decide _); [|reflexivity].
destruct (FLOOKUP (eshapes s) _); [|reflexivity].
destruct (_ && _)%bool; [|reflexivity].
later_clock.
- resume_entry H.
destruct (evaluate (body,set_locals ls (dec_clock s))) as [[res|] next];
[destruct res|]; try reflexivity.
destruct (_ && _)%bool; [|reflexivity].
destruct (evaluate (q,_)) as [rr finish] eqn:Tail.
pose proof (evaluate_clock _ _ _ _ Tail) as Clock.
exact Clock.
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1).
cbn [negb].
destruct (evaluate (p,dec_clock s)) as [[res|] next]; [destruct res|];
try reflexivity; apply (eval_exit_le _ next).
- rewrite H. cbn [ValWord]. assert (Nonzero : bool_decide (w = n2w 0) = false).
{ destruct (bool_decide _) eqn:Zero; [apply bool_decide_spec in Zero; contradiction|reflexivity]. }
rewrite Nonzero, (proj2 (N.eqb_neq _ _) H1).
cbn [negb]. rewrite H2. destruct H3 as [->| ->]; reflexivity.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) eq_refl), H1.
rewrite (proj2 (bool_decide_spec _) H2), H3. reflexivity.
- resume_entry H. rewrite H0.
rewrite (proj2 (bool_decide_spec _) H1), (proj2 (bool_decide_spec _) H2).
destruct (evaluate (q,_)); reflexivity.
Qed.

Theorem reached_exit_clock {F} root (start : state 64 F) p s :
reached root start p s -> clock (snd (evaluate (root,start))) <= clock s.
Proof.
intros Path.
assert (Bound : clock (snd (evaluate (root,start))) <= clock (snd (evaluate (p,s)))).
{ induction Path; [reflexivity|].
eapply N.le_trans; [exact IHPath|exact (child_exit_clock _ _ _ _ H)]. }
eapply N.le_trans; [exact Bound|].
destruct (evaluate (p,s)) as [r t] eqn:Run. exact (evaluate_clock _ _ _ _ Run).
Qed.
End Qz630.

Module Qz631.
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

Local Abbreviation alloc_body := (function_body guestFn_alloc).

Lemma heap_alloc_binding_cases {F} key sh args tail (s t : state 64 F) r :
code s = guest_table ->
evaluate (DecCall key sh (strlit "alloc") args tail,s) = (r,t) ->
(forall a, memory t a = memory s a) \/
exists size ls v mid last,
extra.OPT_MMAP (eval s) args = Some [ValWord size] /\
has_word (set_locals ls (dec_clock s)) (strlit "n") size /\
evaluate (alloc_body,set_locals ls (dec_clock s)) = (Some (panSem.Return v),mid) /\
evaluate (tail,set_var key v (set_locals (locals s) mid)) = (r,last) /\
memory t = memory last /\ (forall a, memory mid a = memory s a).
Proof.
intros Code Run. rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args; [|injection Run as <- <-; now left].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:Lookup;
[|injection Run as <- <-; now left].
destruct (clock s =? 0); [injection Run as <- <-; now left|].
rewrite fix_clock_evaluate in Run.
rewrite Code in Lookup.
destruct (unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as (size & -> & Param & ->).
destruct (evaluate (alloc_body,_)) as [res mid] eqn:Allocated.
assert (Mem : forall a, memory mid a = memory s a).
{ intro a. apply (read_table_keeps_cell alloc_body (set_locals ls (dec_clock s)) mid res a).
- exact Code.
- vm_compute; reflexivity.
- reflexivity.
- exact Allocated. }
destruct res as [[]|]; try solve [injection Run as <- <-; now left].
destruct (_ && _)%bool in Run; [|injection Run as <- <-; now left].
destruct (evaluate (tail,_)) as [rr last] eqn:Tail. injection Run as <- <-.
right. exists size,ls,v,mid,last. repeat split; try assumption.
Qed.

Section RecordPrefix.
Variables (slot_key:mlstring) (width:N).
Definition record_prefix_all {F} p :=
forall (s t : state 64 F) tab r,
mapped s -> has_word s slot_key tab -> w2n tab + width <= dimword 64 ->
evaluate (p,s) = (r,t) -> forall a, w2n a+8 <= w2n tab -> memory t a = memory s a.

Lemma record_all_return {F} e : @record_prefix_all F (panLang.Return e).
Proof.
intros s t tab r _ _ _ Run a _.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run.
destruct (eval s e); [destruct (_ <=? _) in Run|]; injection Run as _ <-; reflexivity.
Qed.

Lemma record_all_local {F} k sh e q :
k <> slot_key -> @record_prefix_all F q -> @record_prefix_all F (Dec k sh e q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run.
destruct (eval s e) as [v|]; [|injection Run as _ <-; reflexivity].
destruct (bool_decide _); [|injection Run as _ <-; reflexivity].
destruct (evaluate (q,_)) as [rr last] eqn:Body. injection Run as <- <-.
exact (Tail (set_var k v s) last tab rr Map (bind_other _ _ _ _ _ Name Ptr)
Fit Body a Below).
Qed.

Lemma record_all_allocate {F} k sh args q :
k <> slot_key -> @record_prefix_all F q ->
@record_prefix_all F (DecCall k sh (strlit "alloc") args q).
Proof.
intros Name Tail s t tab r Map Ptr Fit Run a Below.
destruct (heap_alloc_binding_cases k sh args q s t r (proj1 Map) Run)
as [Keep|(size & ls & v & mid & last & _ & _ & Alloc & Execute & Memory & Keep)].
- exact (Keep a).
- rewrite Memory.
set (entry := set_var k v (set_locals (locals s) mid)) in *.
assert (EPtr : has_word entry slot_key tab) by (apply bind_other; [exact Name|exact Ptr]).
assert (EMap : mapped entry) by
exact (mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Alloc Map).
rewrite (Tail entry last tab r EMap EPtr Fit Execute a Below).
exact (Keep a).
Qed.

Lemma record_all_store {F} e off q :
off < width -> @record_prefix_all F q ->
@record_prefix_all F (Seq (Store (increment slot_key (n2w off)) e) q).
Proof.
intros Offset Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run. rewrite fix_clock_evaluate in Run.
destruct (evaluate (Store (increment slot_key (n2w off)) e,s)) as [rr next] eqn:Write.
destruct rr as [res|].
- injection Run as <- <-. rewrite evaluate_eqn in Write. cbn [evaluate_body] in Write.
rewrite (increment_eval _ _ _ _ Ptr) in Write. cbn [ValWord] in Write.
destruct (eval s e); [|injection Write as _ <-; reflexivity].
destruct (mem_stores _ _ _ _) in Write; [discriminate Write|].
injection Write as _ <-. reflexivity.
- assert (NextPtr : has_word next slot_key tab) by
(unfold has_word; rewrite (proj1 (store_keeps_bindings _ _ _ _ Write)); exact Ptr).
rewrite (Tail next t tab r (mapped_preserved _ _ _ _ Write Map) NextPtr Fit Run a Below).
eapply (store_above s next _ _ (tab + n2w off)%w (w2n tab) Map
(increment_eval _ _ _ _ Ptr)); [rewrite frame_slot_offset by lia; lia|exact Write|lia].
Qed.

Lemma record_all_read {F} head q :
read_only no_reads head = true -> Qz42.framed slot_key head = true ->
@record_prefix_all F q -> @record_prefix_all F (Seq head q).
Proof.
intros Read Frame Tail s t tab r Map Ptr Fit Run a Below.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run. rewrite fix_clock_evaluate in Run.
destruct (evaluate (head,s)) as [rr next] eqn:First.
pose proof (f_equal fst (read_only_sound _ (@no_reads_sound F) _ Read
_ _ _ (proj1 Map) First)) as Same.
destruct rr.
- injection Run as <- <-. exact (f_equal (fun m => m a) Same).
- assert (NextPtr : has_word next slot_key tab) by
(unfold has_word; rewrite (Qz42.framed_sound _ _ Frame _ _ _ First Logic.I); exact Ptr).
rewrite (Tail next t tab r (mapped_preserved _ _ _ _ First Map) NextPtr Fit Run a Below).
exact (f_equal (fun m => m a) Same).
Qed.

End RecordPrefix.

Definition header_prefix_all {F}:=@record_prefix_all (strlit "t") 88 F.
Lemma header_all_return {F} e : @header_prefix_all F (panLang.Return e).
Proof. exact(@record_all_return (strlit "t") 88 F e). Qed.

Lemma header_all_local {F} k sh e q :
k <> strlit "t" -> @header_prefix_all F q -> @header_prefix_all F (Dec k sh e q).
Proof. exact(@record_all_local (strlit "t") 88 F k sh e q). Qed.

Lemma header_all_allocate {F} k sh args q :
k <> strlit "t" -> @header_prefix_all F q ->
@header_prefix_all F (DecCall k sh (strlit "alloc") args q).
Proof. exact(@record_all_allocate (strlit "t") 88 F k sh args q). Qed.

Lemma header_all_store {F} e off q :
off < 88 -> @header_prefix_all F q ->
@header_prefix_all F (Seq (Store (increment (strlit "t") (n2w off)) e) q).
Proof. exact(@record_all_store (strlit "t") 88 F e off q). Qed.

Lemma header_all_read {F} head q :
read_only no_reads head = true -> Qz42.framed (strlit "t") head = true ->
@header_prefix_all F q -> @header_prefix_all F (Seq head q).
Proof. exact(@record_all_read (strlit "t") 88 F head q). Qed.

Lemma checked_header_prefix_all {F} : @header_prefix_all F constructor_tail.
Proof.
unfold constructor_tail, function_body. cbn [guestFn_htab_new body].
repeat first [apply header_all_return|apply header_all_local; [discriminate|]|
apply header_all_allocate; [discriminate|]|
lazymatch goal with |- header_prefix_all (Seq (Store (Op asm.Add [_;Const (n2w ?off)]) ?e) ?q) =>
apply (header_all_store e off q); [vm_compute; reflexivity|] end|
apply header_all_read; [reflexivity|reflexivity|]].
Qed.

Theorem fresh_table_keeps_cell {F} (s t : state 64 F) hp r a :
mapped s -> heap_ptr_at s hp -> w2n hp <= w2n heap_limit ->
w2n a + 8 <= w2n hp ->
evaluate (function_body guestFn_htab_new,s) = (r,t) ->
memory t a = memory s a.
Proof.
intros Map Heap Limit Below Run.
change (evaluate (DecCall (strlit "t") One (strlit "alloc")
[Const (n2w 88)] constructor_tail,s) = (r,t)) in Run.
destruct (heap_alloc_binding_cases _ _ _ _ s t r (proj1 Map) Run)
as [Keep|(size & ls & val & mid & last & Args & Param & Alloc & Tail & Memory & Keep)].
- exact (Keep a).
- change (Some [ValWord (n2w 88 : word 64)] = Some [ValWord size]) in Args.
injection Args as <-.
destruct (heap_alloc_return (set_locals ls (dec_clock s)) mid (n2w 88) val
(proj1 Map) Param Alloc) as (base & Base & Size & _ & -> & _ & _).
change (heap_ptr_at s base) in Base. unfold heap_ptr_at in Heap, Base.
rewrite Heap in Base. injection Base as <-.
specialize (Size Limit).
change (w2n (n2w 88 : word 64)) with 88 in Size.
assert (Fit : w2n hp + 88 <= dimword 64) by
(pose proof (w2n_lt (heap_next hp (n2w 88))); lia).
rewrite Memory.
set (entry := set_var (strlit "t") (ValWord hp) (set_locals (locals s) mid)) in *.
rewrite (checked_header_prefix_all entry last hp r
(mapped_preserved _ (set_locals ls (dec_clock s)) _ _ Alloc Map)
(bind_same _ _ _) Fit Tail a Below).
exact (Keep a).
Qed.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.




Import Qz630 Qz628.
End Qz631.

Module Qz632.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz5 Qz18 Qz1 Qz81 Qze1 Qz31e Qz319 Qz3ac Qz333 Qz3ae Qz318 Qz5bd Qz5be Qz5bf Qz317 Qz5c0 Qz382 Qz3b3 Qz5fa Qz5fb Qz331 Qz5fc Qz5fd Qz316 Qz330 Qz5d5 Qz1e Qzd4 Qz2ac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz5ff Qz3ad Qz31b Qz4f Qze3.
Import Qz600 Qz3.
Definition table_set_entry_observer (p:prog 64) :=
match p with Dec key _ _ _ => bool_decide(key=strlit "klen") | _=>false end.
Example setter_floor_checked :
forallb(excluded_entry table_set_entry_observer Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz632.

Module Qz633.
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
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz52e Qz52d.
Import Qz5b0.
Lemma leaf_copy_outside_key {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
forall a,(w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Theorem constructed_leaf_outside_writes {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside Out Dist CountDist.
transitivity(memory u a).
2:{ exact(leaf_copy_outside_key two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy a Outside). }
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.

Import Qz521.
Theorem constructed_leaf_before_arrays {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a+8<=w2n keys ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V Layout Run a Before Count.
pose proof Layout as ((H & NRoom & ORoom) & Ix & Pos & Low & Space & _).
apply(constructed_leaf_outside_writes s t tab idx size stride keys nodes order pos cap value ret Code T I V Layout Run a);[left;lia| | |exact Count].
- intros (off & Off & Eq). apply(f_equal w2n) in Eq.
destruct Off as [<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in Eq by
(first [exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n heap_limit) with 2952790016 in ORoom;lia]);lia.
- intros Eq. apply(f_equal w2n) in Eq. rewrite(order_slot_unsigned _ _ cap ORoom Pos) in Eq;lia.
Qed.
End Qz633.

Module Qz634.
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
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz530.
Import Qz5b0.
Import Qz633 Qz52d.
Theorem unused_leaf_write_exclusions {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n a) ->
~internal_cells nodes next a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->
memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell KeyOut NodeOut OrderOut CountOut NextOut.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
transitivity(memory pre cell);[exact(constructed_leaf_outside_writes pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell KeyOut NodeOut OrderOut CountOut)|].
change(memory z cell=memory entry cell);apply Outside.
exact NextOut.
Qed.
End Qz634.

Module Qz635.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz153 Qz568.
Import Qz569.
Lemma key_relocation_cells {F} (s t:state 64 F) tab heap old cap stride lanes q ret:
stride=8*lanes ->
growth_stage_entry s tab heap cap stride ->gas_cell s tab 32=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+(cap+1)*stride<=w2n heap ->
(2*cap+1)*stride<dimword 64 ->(cap+1)*stride+32<dimword 64 ->
evaluate(grow_stage(strlit "keys")32(Var Local(strlit "stride"))q,s)=(Some(panSem.Return ret),t) ->
exists (w fin:state 64 F) next,growth_stage_entry w tab next cap stride /\w2n heap+(2*cap+1)*stride<=w2n next /\gas_cell w tab 32=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i,w2n i<(cap+1)*lanes ->memory w(order_slot heap i)=memory s(order_slot old i).
Proof.
intros Str (Code & T & Loc & N & Hp & Below & Limit) Old As Ad Apart Large Small E.
destruct(heap_bind_frames (strlit "keys") _ _ s t heap _ ret Code Hp Limit (growth_amount_named s _ (Var Local(strlit "stride")) _ stride N (proj2 Loc)) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:growth_locals u cap stride) by(destruct Loc as (I & K);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:has_word u(strlit "keys")heap) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert(Room:w2n heap+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt next);nia).
assert(Source:eval u(table_arg 32)=Some(ValWord old)) by(eapply copied_table_source;[exact Tu|unfold gas_cell;rewrite Mu;exact Old|exact Copy]).
pose proof(grow_amount_eval u (Var Local(strlit "stride")) cap stride (proj1 Locu) (proj2 Locu)) as Bytes.
assert(BytesEq:(cap+1)*stride=8*((cap+1)*lanes)) by nia.
rewrite BytesEq in Bytes,Room,Small,Apart.
pose proof(order_slots_copy_call u v (Var Local(strlit "keys")) _ _ old heap ((cap+1)*lanes) Cu Dest Source Bytes ltac:(lia) As Ad Apart Room Copy) as Moved.
pose proof(proj1(discard_done _ _ _ _ Copy)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v(strlit "keys")heap) by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Dv Put) as (_ & Slot & Other).
assert(Global:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert(Ew:growth_stage_entry w tab next cap stride).
{ unfold growth_stage_entry;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold has_word;rewrite Lw;exact Tv|split;[unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold has_word;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold heap_ptr_at;rewrite Gw,Global;exact Hu|split;nia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i Ix;rewrite Other.
- specialize(Moved i ltac:(lia));rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n) in Eq;rewrite order_slot_offset,!frame_slot_offset in Eq by lia;lia.
Qed.
End Qz635.

Module Qz636.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz569 Qz153.
Import Qz635.
Theorem grown_array_retains_keys {F} (s t:state 64 F) tab heap old cap stride lanes ret:
stride=8*lanes -> aligned 3 heap ->
growth_stage_entry s tab heap cap stride ->gas_cell s tab 32=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot heap idx)=memory s(order_slot old idx).
Proof.
intros Str Ah Entry Old Align Low End Fit Large Run;unfold grow_arrays in Run.
pose proof Entry as (_ & _ & _ & _ & _ & Before & Limit).
destruct(key_relocation_cells s t tab heap old cap stride lanes _ ret Str Entry Old Align Ah End (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Run) as (w & fin & nodes & Ew & KeyRoom & Ptr & R1 & F1 & Copied).
destruct(relocation_memory_below (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as (order & x & z & Ex & NodeRoom & _ & AO & KeepN & R2 & F2).
destruct(relocation_memory_below (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as (stop & y & last & Ey & OrderRoom & _ & _ & KeepO & R3 & F3).
destruct Ey as (_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as Finish.
intros idx Ix.
assert(Dst:w2n(order_slot heap idx)=w2n heap+8*w2n idx) by(rewrite order_slot_offset;apply frame_slot_offset;pose proof(w2n_lt nodes);nia).
assert(Header:forall f:N,f<=80 ->w2n(tab+n2w f)%w=w2n tab+f) by(intros;apply frame_slot_offset;pose proof(w2n_lt heap);lia).
rewrite <-F1,<-F2,<-F3,Finish,KeepO,KeepN;try solve[exact(Copied idx Ix)|nia|intro Eq;apply(f_equal w2n) in Eq;rewrite Header in Eq by lia;lia].
Qed.

Theorem grown_table_preserves_keys {F} (s t:state 64 F) tab heap old cap stride lanes ret:
stride=8*lanes -> aligned 3 heap ->
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
gas_cell s tab 32=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot heap idx)=memory s(order_slot old idx).
Proof.
intros Str Ah Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grown_array_retains_keys st last tab heap old cap stride lanes ret Str Ah);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz636.

Module Qz637.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz569 Qz153.
Import Qz635.
Import Parameters SourceSemantics.
Import Qz2f5 Qz541 Qz53c Qz57d Qz57e Qz535 Qz549 Qz581 Qz636.
Lemma relocated_word_bytes {F} (s t:state 64 F) old fresh words:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 fresh ->
sourceBase<=w2n old ->w2n old+8*words<=scratchStart ->
sourceBase<=w2n fresh ->w2n fresh+8*words<=scratchStart ->
(forall i,w2n i<words ->memory t(order_slot fresh i)=memory s(order_slot old i)) ->
forall off,off<8*words ->loaded_byte t(byte_offset fresh off)=loaded_byte s(byte_offset old off).
Proof.
intros Ms Mt End Ao Af Lo Ro Lf Rf Cells off B.
set(i:=off/8);set(j:=off mod 8).
assert(I:i<words) by(unfold i;lia).
assert(J:j<8) by(unfold j;apply N.mod_lt;discriminate).
assert(Off:off=8*i+j) by(apply N.div_mod;discriminate).
assert(Small:scratchStart<dimword 64) by reflexivity.
assert(Lane:forall (p:word 64),aligned 3 p ->sourceBase<=w2n p ->w2n p+8*words<=scratchStart ->
aligned 3(byte_offset p(8*i)) /\ ordinaryDomain(byte_offset p(8*i))).
{ intros p A LoP Room.
assert(Al:aligned 3(byte_offset p(8*i))) by(apply aligned_offset;[exact A|lia|lia]).
split;[exact Al|apply heap_word_access;try rewrite byte_offset_value by lia;lia || assumption]. }
destruct(Lane old Ao Lo Ro) as (A1 & D1);destruct(Lane fresh Af Lf Rf) as (A2 & D2).
assert(Iw:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
specialize(Cells(n2w i)ltac:(rewrite Iw;exact I));rewrite !order_slot_offset,Iw in Cells.
change(memory t(byte_offset fresh(8*i))=memory s(byte_offset old(8*i))) in Cells.
destruct(memory s(byte_offset old(8*i))) as [w] eqn:Src.
rewrite Off,<-!offset_add.
unfold byte_offset at 1 3.
rewrite(aligned_byte_read t _ w j A2 ltac:(rewrite(proj2 Mt);exact D2) Cells J),
(aligned_byte_read s _ w j A1 ltac:(rewrite(proj2 Ms);exact D1) Src J),End;reflexivity.
Qed.
Theorem grown_table_preserves_key_bits {F} (s t:state 64 F) tab heap old cap stride lanes size ret:
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
sourceBase<=w2n old ->w2n tab+88<=w2n old ->w2n old+(cap+1)*stride<=w2n heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 heap ->memaddrs s(tab+n2w 80)%w ->gas_cell s tab 80=Word(n2w cap) ->
memaddrs s(tab+n2w 8)%w ->gas_cell s tab 8=Word(n2w stride) ->gas_cell s tab 32=Word old ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->
key_bit t(slot_address heap i stride)q=key_bit s(slot_address old i stride)q.
Proof.
intros Str Width Map T Hp Base Header SrcEnd Limit Ao Ah D C Ds S Old Fit Large Run.
assert(Before:w2n tab+88<=w2n heap) by lia.
pose proof(grown_table_preserves_keys s t tab heap old cap stride lanes ret Str Ah (proj1 Map) T Hp Before Limit D C Ds S Old Ao Header SrcEnd Fit Large Run) as Cells.
destruct(grow_relocated_arrays s t tab heap cap stride ret (proj1 Map) T Hp Before Limit D C Ds S Fit Large Run) as ((nodes & order & (_ & NodeEnd & OrdEnd) & _ & KeyEnd & _) & _).
change(w2n heap_limit) with scratchStart in *.
assert(Suffix:w2n heap+8*((cap+1)*lanes)<=scratchStart) by nia.
pose proof(relocated_word_bytes s t old heap ((cap+1)*lanes) Map (mapped_preserved _ _ _ _ Run Map)
(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Ao Ah Base ltac:(nia) ltac:(lia) Suffix Cells) as Bytes.
intros i q I Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
unfold key_bit;fold j;unfold slot_address;change (loaded_byte t(byte_offset(byte_offset heap(w2n i*stride))j)) with (loaded_byte t(byte_offset heap(w2n i*stride)+n2w j)%w).
change(byte_offset heap(w2n i*stride)+n2w j)%w with (byte_offset(byte_offset heap(w2n i*stride))j).
change(byte_offset old(w2n i*stride)+n2w j)%w with (byte_offset(byte_offset old(w2n i*stride))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End Qz637.

Module Qz638.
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
Import Qz16c.
Import Qz188.
Import Qz53e.
Import alignment.
Lemma final_growth_aligned {F} (s t:state 64 F) cap stride tab order ret:
growth_stage_entry s tab order cap stride ->
evaluate(grow_stage(strlit "order")48(Const(n2w 8))grow_finish,s)=(Some(panSem.Return ret),t) ->
forall stop,heap_ptr_at t stop ->aligned 3 stop.
Proof.
intros (C & T & L & N & Hp & Room & Lim) Run stop Read.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & last & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(growth_amount_named _ _ _ _ _ N (eq_refl:eval s(Const(n2w 8))=Some(ValWord(n2w 8)))) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(heap_alloc_return entry z _ val C ltac:(reflexivity) Call) as (base & _ & _ & _ & -> & _ & G) end.
lazymatch type of Body with evaluate(?q,?st)=_=>pose proof(globals_check_sound _ copy_globals_env q eq_refl st last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Body) as Same end.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord stop)) in Read;rewrite Same in Read;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord stop)) in Read.
rewrite G,FLOOKUP_UPDATE in Read;injection Read as <-;apply aligned_align.
Qed.
Lemma relocated_stages_frontier {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
(relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n heap_limit /\aligned 3 stop.
Proof.
intros Entry Fit Large E;unfold grow_arrays in E.
pose proof Entry as (_ & _ & _ & _ & _ & Low & _).
destruct (relocation_frames (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry E)
as (nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result & G1).
destruct (relocation_frames (strlit "nodes") 40 (Const(n2w 32)) _ cap stride 32 w fin tab nodes ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew Run)
as (order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2 & G2).
destruct (relocation_frames (strlit "order") 48 (Const(n2w 8)) _ cap stride 8 x z tab order ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex Run2)
as (stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3 & G3).
assert (Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> gas_cell t tab f=gas_cell y tab f).
{ intros f Cases;pose proof(growth_finish_header cap stride f ltac:(lia) ltac:(lia) y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3) as H.
unfold growth_header_post,gas_cell in *;rewrite <-Result,<-Result2,<-Result3,H;destruct (N.eqb_spec f 80);[lia|reflexivity]. }
assert (Heap:exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n heap_limit /\aligned 3 stop).
{ assert(H:heap_ptr_at z stop) by(unfold heap_ptr_at;rewrite <-G3,(globals_check_sound _ copy_globals_env grow_finish eq_refl y last _ Cy Run3);exact Hp).
exists order,stop;split;[rewrite(Last 48 ltac:(auto));exact Ord|split;[unfold heap_ptr_at;rewrite <-G1,<-G2;exact H|]].
split;[exact OrderRoom|split;[exact Limit|exact(final_growth_aligned x z cap stride tab order ret Ex Run2 stop H)]]. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocation_frontier {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\ w2n ord+(2*cap+1)*8<=w2n stop /\ w2n stop<=w2n heap_limit /\aligned 3 stop.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_stages_frontier st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz638.

Module Qz639.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz17e Qz560 Qz505 Qz521 Qz52c.
Import Qz566.
Lemma finish_node_footprint {F} (s t:state 64 F) tab idx ret:
has_word s(strlit "t")tab ->leaf_table_slot s tab 64 idx ->
evaluate(node_finish,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(tab+n2w 64)%w -> memory t a=memory s a.
Proof.
intros T [D64 Next] Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Writes & ->).
change(eval s(table_arg 64)=Some v) in Read;rewrite(header_read_at _ _ _ _ T D64 Next) in Read;injection Read as <-.
set(pre:=set_var(strlit "n")(ValWord idx)s) in *.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Np:has_word pre(strlit "n")idx) by apply bind_same.
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) Tp) (increment_eval _ _ _ (n2w 1) Np) Put) as (_ & Slot & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as (L & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Np in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
exact Other.
Qed.
Theorem grow_call_node_cells {F} (s t:state 64 F) tab heap old cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
gas_cell s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists nodes,gas_cell t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane))).
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Old Al Lo Hi Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grown_table_preserves_node_cells entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
End Qz639.

Module Qz63a.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz563 Qz565.
Import Qz378.
Definition growth_header_offset (off:N) := off=16 \/ off=32 \/ off=40 \/ off=48 \/ off=80.
Theorem grow_arrays_outside {F}(s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Entry Fit Large Run cell Low Apart;unfold grow_arrays in Run.
pose proof Entry as(_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_below (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as(nodes & w & fin & Ew & KRoom & _ & _ & KeepK & R1 & F1).
destruct(relocation_memory_below (strlit "nodes") 40 (panLang.Const(n2w 32)) _ cap stride 32 w fin tab nodes ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew R1) as(order & x & z & Ex & NRoom & _ & _ & KeepN & R2 & F2).
destruct(relocation_memory_below (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as(stop & y & last & Ey & ORoom & _ & _ & KeepO & R3 & F3).
destruct Ey as(_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as End.
rewrite <-F1,<-F2,<-F3,End,KeepO,KeepN,KeepK;auto;try (apply Apart;unfold growth_header_offset;tauto);lia.
Qed.
Theorem grow_preserves_outside {F}(s t:state 64 F) tab heap cap stride ret:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w ->gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w ->gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off, growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grow_arrays_outside st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz63a.

Module Qz63b.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Qz569 Qz153.
Import Qz635.
Import Parameters SourceSemantics.
Import Qz2f5 Qz541 Qz53c Qz57d Qz57e Qz535 Qz549 Qz636.
Import Qz184 Qz637 Qz566 Qz582 Qz585 Qz189 Qz527.
Import Qz638 Qz5ae Qz5a4 Qz16b.

Import Qz536 Qz17e Qz581 Qz50.
Import Qz155 Qz16d.
Import Qz63a Qz639 Qz16c Qz5bb Qz68.
Lemma grow_call_outside {F}(s t:state 64 F) tab heap cap stride idx:
code s=guest_table ->has_word s(strlit "t")tab ->heap_ptr_at s heap ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w stride) ->leaf_table_slot s tab 64 idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
leaf_table_slot t tab 64 idx /\(forall cell,w2n cell+8<=w2n heap ->
(forall off,growth_header_offset off ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell).
Proof.
intros Code T Hp Low Lim (Dc & Cap) (Ds & Str) (Dn & Idx) Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
split.
- split;[change(memaddrs mid (tab+n2w 64)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dn|].
pose proof(grow_header_result en mid tab heap cap stride 64 ret ltac:(auto) Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body) as Keep.
change(gas_cell mid tab 64=panSem.Word idx);change(gas_cell mid tab 64=gas_cell en tab 64) in Keep;exact(eq_trans Keep Idx).
- exact(grow_preserves_outside en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds Str Fit Large Body).
Qed.
Theorem node_allocation_outside {F}(s t:state 64 F) tab heap cap stride next ret:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n heap ->
(forall off,(growth_header_offset off \/ off=64) ->cell<>(tab+n2w off)%w) ->memory t cell=memory s cell.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run cell Below Apart.
assert(Dist:cell<>(tab+n2w 64)%w) by(apply Apart;right;reflexivity).
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord next) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval two grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert(I:has_word two(strlit "next")next) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct(cap<?w2n next);reflexivity. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard.
destruct(N.ltb_spec cap(w2n next)) as [Grow|No].
- change(evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_outside two u tab heap cap stride next Code T2 Hp Low Lim (conj Dc C) (conj Ds S) (conj Dn Nv) Fit Large Guard) as(Slot & Frame).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
exact(eq_trans(finish_node_footprint u finish tab next ret Tu Slot End cell Dist)(Frame cell Below (fun off H=>Apart off (or_introl H)))).
- change(evaluate(panLang.Skip,two)=(None,u)) in Guard;rewrite evaluate_eqn in Guard;injection Guard as <-.
exact(finish_node_footprint two finish tab next ret T2 (conj Dn Nv) End cell Dist).
Qed.
End Qz63b.

Module Qz63c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz63b Qz378 Qz62d Qz63a Qz3 Qz5 Qz16b Qz159 Qz4f Qz4a Qz167 Qz16c Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem allocating_node_keeps_saved_packet {F} (s t:state 64 F)
tab heap cap stride next ret out scratch frame:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall a,cells(saved_arena_packet out scratch frame)a -> memory t a=memory s a.
Proof.
intros Code Table Header Heap Fits Limit Cap Small Large Room Apart Run a Owned.
apply(node_allocation_outside s t tab heap cap stride next ret Code Table Header Heap Fits
Limit Cap Small Large Run a (saved_arena_packet_owned_below _ _ _ _ Room a Owned)).
intros off Offset Clash. unfold growth_header_offset in Offset.
cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
apply(f_equal w2n) in Clash. destruct Owned as [->| ->];
rewrite !frame_slot_offset in Clash by(pose proof(w2n_lt heap);lia);lia.
Qed.
End Qz63c.

Module Qz63d.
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
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz53f.
Import Qz63b Qz530 Qz5b0 Qz5b1 Qz5a4.
Import Qz633 Qz63c Qz62d Qz378.
Theorem growing_leaf_keeps_saved_cells {F} (s t:state 64 F) tab heap next size stride keys nodes order pos cap value ret out scratch frame :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
2<=cap -> cap<w2n next<=cap+1 -> insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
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
destruct(grown_node_table_layout entry z tab heap next size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap next cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n next));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

intros Fits Apart cell Owned.
pose proof(saved_arena_packet_owned_below out scratch frame heap Fits cell Owned) as Below.
pose proof(next_leaf_layout pre tab heap ns ord pos size stride (2*cap) next Lz ltac:(lia)) as Lp.
transitivity(memory pre cell).
- apply(constructed_leaf_before_arrays pre fin tab next size stride heap ns ord pos (2*cap) value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell Below).
intros Eq;apply(f_equal w2n) in Eq;cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
destruct Owned as [->| ->];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia.
- exact(allocating_node_keeps_saved_packet entry z tab heap cap stride next _ out scratch frame (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Fits Apart Node cell Owned).
Qed.
End Qz63d.

Module Qz63e.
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
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz50f Qz530.
Import Qz5b0.
Import Qz633 Qz52d.
Import Qz634 Qz63d Qz378 Qz62d Qz521.
Definition outside_array (cell base:word 64) (size:N) :=
w2n cell+8<=w2n base \/ w2n base+size<=w2n cell.

Lemma outside_array_excludes_node tab nodes order cap idx a :
array_ranges tab nodes order cap ->w2n idx<=cap ->outside_array a nodes ((cap+1)*32) ->
~internal_cells nodes idx a.
Proof.
intros (_ & NR & ORoom) Ix N;unfold outside_array in N.
intros (off & Field & Eq). apply(f_equal w2n) in Eq.
destruct Field as [<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in Eq by
(first [exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);change(w2n heap_limit) with 2952790016 in ORoom;lia]);
rewrite w2n_n2w in Eq;change(dimword 64) with 18446744073709551616 in Eq;rewrite N.mod_small in Eq by lia;destruct N;lia.
Qed.

Theorem leaf_allocation_keeps_saved_cells {F} (s t:state 64 F)
tab heap next size stride keys nodes order pos cap value ret out scratch frame :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->
w2n heap<=w2n heap_limit ->2<=cap ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
(forall a,cells(saved_arena_packet out scratch frame)a ->
outside_array a keys ((cap+1)*stride) /\outside_array a nodes ((cap+1)*32) /\
outside_array a order ((cap+1)*8)) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,cells(saved_arena_packet out scratch frame)a ->memory t a=memory s a.
Proof.
intros M T V Head Hp Low Lim Min Max Pos Layout Fits Apart Arrays Run a Owned.
destruct(N.le_gt_cases(w2n next)cap) as [InCap|Grow].
2:{ exact(growing_leaf_keeps_saved_cells s t tab heap next size stride keys nodes order pos cap
value ret out scratch frame M T V Head Hp Low Lim Min (conj Grow Max) Layout Run Fits Apart a Owned). }
destruct(Arrays a Owned) as [K [N O]];unfold outside_array in *.
pose proof Layout as ((TH & NR & ORoom) & KL & KR & P & W & _).
assert(Header:forall off,off<88 ->a<>(tab+n2w off)%w).
{ intros off Bound Eq;apply(f_equal w2n) in Eq.
cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
destruct Owned as [->| ->];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia. }
apply(unused_leaf_write_exclusions s t tab next size stride keys nodes order pos cap value ret
M T V Head InCap (Pos InCap) Layout Run a).
- destruct K as [K|K];[left;lia|right].
pose proof(N.mul_le_mono_r _ _ stride InCap) as Step. rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(outside_array_excludes_node tab nodes order cap next a);[exact(proj1 Layout)|exact InCap|exact N].
- intro Eq. apply(f_equal w2n) in Eq. rewrite(order_slot_unsigned _ _ cap ORoom P) in Eq;destruct O;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End Qz63e.

Module Qz63f.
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

Import Qz505 Qz528.
Import Qz52c.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import Qz5a4 Qz189.
Import Qz18c Qz510 Qz5b0 Qz5b1 Qz584 Qz512 Qz531 Qz52d.
Import Qz63e.
Lemma relink_outside_regions {F}(s t:state 64 F) tab nodes order cap ni nl n p ret cell:
array_ranges tab nodes order cap ->cell<>(tab+n2w 56)%w -> outside_array cell nodes ((cap+1)*32) ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R Header A BI BL BN BP T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run cell) as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off)) by(intros i off Ix Off Eq;apply(outside_array_excludes_node tab nodes order cap i cell R Ix A);exists off;auto).
cbn [relink_word_pairs List.In] in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem internal_outside_regions {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,cell<>(tab+n2w 56)%w ->cell<>(tab+n2w 64)%w ->outside_array cell nodes ((cap+1)*32) ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
intros cell Root Count Apart;transitivity(memory pre cell).
- eapply(relink_outside_regions pre fin tab nodes order cap ni nl n p ret cell Range Root Apart BI BL BN BP Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia]).
assert(H:unused_node_header entry tab ni(n2w cap)) by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(unused_internal_words entry z tab nodes ni (n2w cap) d _ Code eq_refl eq_refl H Bound Ns0 Call) as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,initialized_word_elsewhere by exact(outside_array_excludes_node tab nodes order cap ni cell R BI Apart);destruct(decide _);[exfalso;apply Count;congruence|reflexivity].
Qed.
End Qz63f.

Module Qz640.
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
Import Qz5b3 Qz5b1 Qz5b0.
Import Qz63e Qz63f Qz62d Qz378 Qz63d.
Definition packet_excludes_arrays out scratch frame keys nodes order stride cap :=
forall a,cells(saved_arena_packet out scratch frame)a ->
outside_array a keys ((cap+1)*stride) /\outside_array a nodes ((cap+1)*32) /\outside_array a order ((cap+1)*8).
Lemma packet_excludes_header out scratch frame tab (heap:word 64) :
w2n tab+88<=w2n heap ->w2n out+96<=w2n heap ->
(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall a,cells(saved_arena_packet out scratch frame)a ->forall off,off<88 ->a<>(tab+n2w off)%w.
Proof.
intros Low Fits Apart a Owned off Bound Eq;apply(f_equal w2n) in Eq;
cbn [saved_arena_packet separating_conjunction word_points_to cells] in Owned.
destruct Owned as [->| ->];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem spare_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Room Pos BN BP Hp Low Lim Min M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros Fits Apart Arrays cell Owned;
pose proof(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned) as Header;
transitivity(memory pre cell).
- exact(internal_outside_regions pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell (Header 56 ltac:(lia)) (Header 64 ltac:(lia)) (proj1(proj2(Arrays cell Owned)))).
- exact(leaf_allocation_keeps_saved_cells entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos) Lay Fits Apart Arrays Call cell Owned).
Qed.
End Qz640.

Module Qz641.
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
Theorem growing_internal_layout_and_cells {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret out scratch frame:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (exists ns ord,array_ranges tab ns ord (2*cap) /\w2n heap<=w2n ns /\leaf_table_slot t tab 40 ns) /\
(w2n out+96<=w2n heap -> (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell).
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
- intros Fits Apart cell Owned.
pose proof(saved_arena_packet_owned_below out scratch frame heap Fits cell Owned) as Below.
transitivity(memory pre cell).
+ change(memory fin cell=memory pre cell);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
apply(outside_array_excludes_node tab ns ord (2*cap) idx cell Range ltac:(lia)).
left;pose proof Lz as(_ & _ & Space & _);lia.
+ exact(allocating_node_keeps_saved_packet entry z tab heap cap stride idx _ out scratch frame (proj1 M)
eq_refl Head Hp Low Lim ltac:(lia) Fit Large Fits Apart Node cell Owned).
Qed.



Import Qz510.
End Qz641.

Module Qz642.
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
Import Qz5b3 Qz5b1 Qz5b0.
Import Qz63e Qz63f Qz62d Qz378 Qz63d.
Import Qz640 Qz540 Qz641 Qz5bb.
Theorem growing_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_leaf_layout entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call) as(ns & ord & stop & -> & _ & _ & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros Fits Apart cell Owned;
pose proof(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned) as Header;
pose proof(saved_arena_packet_owned_below _ _ _ _ Fits cell Owned) as Below;
transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(left;pose proof Layout as(_ & _ & Room & _);lia).
exact(internal_outside_regions pre fin tab heap ns ord(pos+n2w 1)%w size stride (2*cap)(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) ltac:(lia) ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell (Header 56 ltac:(lia)) (Header 64 ltac:(lia)) NodeOut).
- exact(growing_leaf_keeps_saved_cells entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call Fits Apart cell Owned).
Qed.
Theorem internal_resize_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_layout_and_cells entry z tab heap keys nodes order pos size stride cap ni d id out scratch frame M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & (ns & ord & Range & After & Ns) & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
intros Fits Apart cell Owned;
pose proof(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned) as Header;
pose proof(saved_arena_packet_owned_below _ _ _ _ Fits cell Owned) as Below;
transitivity(memory pre cell).
- assert(NodeOut:outside_array cell ns ((2*cap+1)*32)) by(left;lia).
eapply(relink_outside_regions pre fin tab ns ord (2*cap) ni nl n p ret cell Range (Header 56 ltac:(lia)) NodeOut ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].

- exact(Frame Fits Apart cell Owned).
Qed.
Theorem edge_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret out scratch frame:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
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
intros Fits Apart Arrays cell Owned;transitivity(memory pre cell).
- assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_saved_cells pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret out scratch frame
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail Fits Apart cell Owned).
- exact(leaf_allocation_keeps_saved_cells entry z tab heap next size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Pos) Lay Fits Apart Arrays Call cell Owned).
Qed.
End Qz642.

Module Qz643.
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
Theorem searched_pair_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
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
intros Fits Apart Arrays cell Owned;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
assert(Hpu:heap_ptr_at u heap) by(change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u) by(change(mapped(state_frame u));rewrite Fr;exact M).
destruct(N.lt_trichotomy (w2n next) cap) as[Free|[Edge|Full]].
- exact(spare_pair_saved_cells u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU ltac:(lia) (Pos ltac:(lia)) BN BP Hpu Low Lim Min Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(edge_pair_saved_cells u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min Edge (Pos ltac:(lia)) BN BP Mu Tu Du Vu I P Tail Fits Apart Arrays cell Owned).
- exact(growing_pair_saved_cells u fin tab heap keys nodes order pos size stride cap next i p d value ret out scratch frame LayU Hpu Low Lim Min (conj Full Room) BN BP Mu Tu Du Vu I P Tail Fits Apart cell Owned).
Qed.
End Qz643.

Module Qz644.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz14a Qz378 Qz583 Qz18c Qz14e.

Open Scope N_scope.
Local Opaque evaluate.

Theorem existing_value_keeps_cell {F} (s t : state 64 F) nodes idx value result a :
eval s (table_arg 40) = Some (ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local (strlit "value")) = Some (panSem.Val value) ->
a <> node_field_word nodes idx (n2w 8) ->
evaluate (update_existing,s) = (result,t) -> memory t a = memory s a.
Proof.
intros Nodes Leaf Value Disjoint Run.
change (evaluate (Seq (Store existing_value_address (Var Local (strlit "value")))
(panLang.Return (Const (n2w 0))),s) = (result,t)) in Run.
rewrite evaluate_eqn in Run. cbn [evaluate_body] in Run. rewrite fix_clock_evaluate in Run.
destruct (evaluate (Store existing_value_address (Var Local (strlit "value")),s))
as [r next] eqn:StoreRun.
assert (Address : eval s existing_value_address =
Some (ValWord (node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address. cbn [eval extra.OPT_MMAP].
rewrite Nodes, Leaf. reflexivity. }
assert (Keep : memory next a = memory s a).
{ rewrite evaluate_eqn in StoreRun. cbn [evaluate_body] in StoreRun.
rewrite Address, Value in StoreRun.
cbn [ValWord flatten mem_stores] in StoreRun. unfold mem_store in StoreRun.
destruct (classical_dec _) in StoreRun; injection StoreRun as _ <-; [|reflexivity].
cbn [set_memory memory]. rewrite combin.APPLY_UPDATE_THM.
destruct (decide _); congruence. }
destruct r.
- injection Run as _ <-. exact Keep.
- rewrite evaluate_eqn in Run. cbn [evaluate_body eval] in Run.
destruct (_ <=? _) in Run; injection Run as _ <-; exact Keep.
Qed.
End Qz644.

Module Qz645.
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
Theorem comparison_keeps_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros Fits Apart Arrays cell Owned;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(existing_value_keeps_cell pre fin nodes leaf value (Some(panSem.Return ret)) cell).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ intro Eq;apply(outside_array_excludes_node tab nodes order cap leaf cell Range ltac:(pose proof(Before leaf Live);lia) (proj1(proj2(Arrays cell Owned))));exists 8;split;[cbn;tauto|exact Eq].
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros Fits Apart Arrays cell Owned;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_saved_cells pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret out scratch frame Lay Index Head Nonzero Room Pos Min Hp Low Lim Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) Side Opp Path New Fits Apart Arrays cell Owned).
Qed.
Theorem public_set_keeps_saved_cells {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next value key ret out scratch frame:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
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
intros Fits Apart Arrays cell Owned;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(comparison_keeps_saved_cells st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret out scratch frame).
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
- exact Fits.
- exact Apart.
- exact Arrays.
- exact Owned.
Qed.
End Qz645.

Module Qz646.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz640 Qz63e Qz62d Qz378.
Lemma first_insert_keeps_saved_cells {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> heap_ptr_at s heap ->w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory post cell=memory s cell);rewrite Else.
- exact(leaf_allocation_keeps_saved_cells entry z tab heap idx size stride keys nodes order pos cap value _ out scratch frame M eq_refl eq_refl Head Hp Low Lim Min ltac:(lia) (fun _=>Bound) Layout Fits Apart Arrays Call cell Owned).
- exact(packet_excludes_header _ _ _ _ _ Low Fits Apart cell Owned 56 ltac:(lia)).
Qed.
Theorem empty_setter_keeps_saved_cells {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap value ret out scratch frame:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> heap_ptr_at s heap ->w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->2<=cap ->
w2n out+96<=w2n heap ->(w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) ->
packet_excludes_arrays out scratch frame keys nodes order stride cap ->
forall cell,cells(saved_arena_packet out scratch frame)cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros Hp Low Lim Min Fits Apart Arrays cell Owned;change(memory fin cell=memory s cell);rewrite <-Mem.
assert(Heap:heap_ptr_at st0 heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
exact(first_insert_keeps_saved_cells st0 fin tab heap idx size stride keys nodes order pos cap value ret out scratch frame (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R Heap Low Lim Min Fits Apart Arrays cell Owned).
Qed.
End Qz646.

Module Qz647.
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
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz5ad Qz158 Qz189 Qz16b Qz159.
Definition separated_setter_layout {F} (s:state 64 F) out scratch frame (heap:word 64) :=
exists tab keys nodes order pos size stride cap next value,
has_word s(strlit "t")tab /\ FLOOKUP(locals s)(strlit "value")=Some(Val value) /\
w2n tab+88<=w2n heap /\ 2<=cap /\ (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) /\
packet_excludes_arrays out scratch frame keys nodes order stride cap /\
((root_known_empty s tab /\node_header s tab (n2w 0) next cap stride /\w2n next<=cap /\
w2n pos<cap /\insertion_table_layout s tab keys nodes order pos size stride cap) \/
(exists key, has_word s(strlit "key")key /\table_key_width size /\
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))).

Lemma separated_setter_keeps_cell {F} (s t:state 64 F) out scratch frame heap ret:
mapped s ->heap_ptr_at s heap ->w2n out+96<=w2n heap ->w2n heap<=w2n heap_limit ->
separated_setter_layout s out scratch frame heap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,cells(saved_arena_packet out scratch frame)a ->memory t a=memory s a.
Proof.
intros M Hp Floor Limit (tab & keys & nodes & order & pos & size & stride & cap & next & value &
T & V & Low & Min & Apart & Arrays & [Empty|Live]) Run.
- destruct Empty as(E & Head & Ix & P & Lay).
exact(empty_setter_keeps_saved_cells s t tab heap next size stride keys nodes order pos cap value ret
out scratch frame M T V E Head Ix P Lay Run Hp Low Limit Min Floor Apart Arrays).
- destruct Live as(key & K & Width & Lay & NZ & Room & Pos).
exact(public_set_keeps_saved_cells s t tab heap keys nodes order pos size stride cap next value key ret
out scratch frame Lay NZ Room Pos Min Hp Low Limit M T V K Width Run Floor Apart Arrays).
Qed.
End Qz647.

Module Qz648.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qz32a Qz627 Qz17c Qz8c Qz1af.
Open Scope N_scope.

Definition merge_update (p : prog 64) :=
match p with
| Call _ f _ | DecCall _ _ f _ _ =>
bool_decide (f = strlit "htab_set") || bool_decide (f = strlit "htab_union_into")
| _ => false
end.

Inductive merge_destination :=
| BlockStateField (offset : N)
| OuterStorageTable
| InnerStorageTable
| UnionParameter.

Definition destination_key (route : merge_destination) : mlstring + N :=
match route with
| BlockStateField offset => inr offset
| OuterStorageTable => inl (strlit "bouter")
| InnerStorageTable => inl (strlit "binner")
| UnionParameter => inl (strlit "dst")
end.







Definition argument_key (dst : exp 64) : option (mlstring + N) :=
match dst with
| Var Local name => Some (inl name)
| panLang.Load One (Op asm.Add [head; tail]) =>
match head, tail with
| Var Global name, Const off =>
if bool_decide (name = strlit "bs") then Some (inr (w2n off)) else None
| _, _ => None
end
| _ => None
end.




Definition merge_destination_sites :=
let merge := strlit "merge_tx_into_block" in
let union := strlit "htab_union_into" in
let insert := strlit "htab_set" in
map (fun offset => (merge,union,1%nat,BlockStateField offset)) [8;16;24;40;48] ++
[(merge,union,1%nat,InnerStorageTable);
(merge,insert,2%nat,OuterStorageTable);
(union,insert,2%nat,UnionParameter)].

Definition matches_destination (caller callee : funname) (dst : exp 64) (args : list (exp 64))
(site : funname * funname * nat * merge_destination) :=
let '(scope,name,arity,route) := site in
bool_decide (caller = scope /\ callee = name /\ List.length args = arity /\
argument_key dst = Some (destination_key route)).

Definition destination_at (caller : funname) (p : prog 64) : option merge_destination :=
match p with
| Call (Some (None,None)) callee (dst :: args) =>
option_map snd (find (matches_destination caller callee dst args) merge_destination_sites)
| _ => None
end.




Definition destination_checked name p :=
match destination_at name p with Some _ => true | None => false end.

Definition merge_destinations_checked
(decl : funname * (list (varname * shape) * (prog 64 * shape))) :=
negb (merge_name (fst decl)) ||
forallb (destination_checked (fst decl)) (collect_decl merge_update decl).







Local Opaque merge_name destination_at merge_destinations_checked FLOOKUP FUPDATE_LIST.
End Qz648.

Module Qz649.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition setter_header (p:prog 64) :=
match p with Dec a One _ (Dec b One _ (DecCall k One f _ (Dec _ One _ _))) =>
bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf")
| _=>false end.
Definition named_setter f := bool_decide(f=strlit "htab_set").
Example setter_incoming_checked :
forallb(declaration_origin setter_header named_setter)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent setter_header (fun _=>false))(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.




Import list.
Import Qz1 Qzef Qz54.
Example setter_decl : FLOOKUP guest_table (strlit "htab_set") =
Some ([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma setter_lookup_words vals ls rt:
lookup_code guest_table (strlit "htab_set") (vals:list(panSem.v 64))=Some(setter,(ls,rt)) ->
exists tab key value, vals=[ValWord tab;ValWord key;ValWord value] /\
FLOOKUP ls (strlit "t")=Some(ValWord tab) /\FLOOKUP ls (strlit "key")=Some(ValWord key) /\
FLOOKUP ls (strlit "value")=Some(ValWord value).
Proof.
unfold lookup_code;rewrite setter_decl;destruct(_ && _)%bool eqn:Good;[|discriminate].
intros E;injection E as <- <-.
apply Bool.andb_true_iff in Good as (_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H: snd (_,One)=shape_of ?v |- _=>destruct(shaped_one v(eq_sym H)) as (? & ->);clear H end.
do 3 eexists;repeat split;reflexivity.
Qed.
End Qz649.

Module Qz64a.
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
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Definition destination_table_layout {F} (s:state 64 F) out scratch frame (heap tab:word 64) :=
let mem:=state_frame s in
exists keys nodes order pos size stride cap next,
w2n tab+88<=w2n heap /\ 2<=cap /\ (w2n tab+88<=w2n out+80 \/ w2n out+96<=w2n tab) /\
packet_excludes_arrays out scratch frame keys nodes order stride cap /\
((root_known_empty mem tab /\node_header mem tab (n2w 0) next cap stride /\w2n next<=cap /\
w2n pos<cap /\insertion_table_layout mem tab keys nodes order pos size stride cap) \/
(table_key_width size /\
ready_routed_table mem tab keys nodes order size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))).
End Qz64a.

Module Qz64b.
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
Import Qz582 Qz581 Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.

Import Qz5b9 Qz58a Qz5a6 Qz5a4 Qz5ae.
Definition growing_set_result {F}(t:state 64 F) tab heap keys nodes order size stride cap pos next:=
ready_routed_table t tab keys nodes order size stride cap pos next \/exists ns ord,
ready_routed_table t tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\table_array_storage t tab (2*cap).
Import Qz5ad.
End Qz64b.

Module Qz64c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz76 Qz334 Qz3ab Qz335.
Definition insertion_heap_helpers:=map strlit ["htab_find_leaf";"memeq";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"].
Definition insertion_heap_table:=fold_left add_arena_routine insertion_heap_helpers allocator_only.
Example setter_heap_checked:arena_check insertion_heap_table (function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem setter_keeps_frontier {F} low:@credit_effect(allocated_through low) F (function_body guestFn_htab_set).
Proof.
refine(credit_check_sound _ (unrelated_heap_floor low) _ _ _ setter_heap_checked).
exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env (allocated_through low)(unrelated_heap_floor low) F) insertion_heap_helpers
allocator_only (allocator_heap_floor low)).
Qed.

Import alignment.
Import finite_map.
Import Qz67 Qz2ef Qz4f Qz159 Qz75 Qz18.
Definition aligned_heap_global (gs:fmap mlstring(panSem.v 64)):=
exists hp,FLOOKUP gs(strlit "heap_ptr")=Some(ValWord hp) /\aligned 3 hp.
Lemma unrelated_heap_alignment gs k v:
safe_destination Global k=true ->aligned_heap_global gs ->aligned_heap_global(gs |+ (k,v)).
Proof.
intros Safe(hp & H & Al);exists hp;split;[|exact Al];rewrite FLOOKUP_UPDATE.
apply bool_decide_spec in Safe;destruct(decide _);intuition congruence.
Qed.
Lemma allocator_aligned_heap {F}:@credit_env aligned_heap_global F allocator_only.
Proof.
intros f OK vs pc ls sh L s t value M (hp & Hp & Al) E;apply bool_decide_spec in OK;subst f.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n value (proj1 M) Arg E) as (p & G & Room & Fit & _ & _ & Gl).
exists(heap_next p n);split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|apply aligned_align].
Qed.
Theorem setter_keeps_heap_alignment {F}:@credit_effect aligned_heap_global F (function_body guestFn_htab_set).
Proof.
refine(credit_check_sound _ unrelated_heap_alignment _ _ _ setter_heap_checked).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) insertion_heap_helpers
allocator_only allocator_aligned_heap).
Qed.
End Qz64c.

Module Qz64d.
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






Lemma grown_storage_alignment {F} (s:state 64 F) tab keys nodes order size stride cap pos next:
ready_routed_table s tab keys nodes order size stride cap pos next ->table_array_storage s tab cap ->
exists heap, heap_ptr_at s heap /\aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
w2n order+(cap+1)*8<=w2n heap.
Proof.
intros (((_ & _ & _ & _ & _ & _ & _ & [_ K] & [_ N] & _ & [_ O]) & _) & _)
(ks & ns & ord & hp & K0 & N0 & O0 & AK & AN & AO & HP & AH & L).
rewrite K in K0;rewrite N in N0;rewrite O in O0;injection K0 as <-;injection N0 as <-;injection O0 as <-.
exists hp;auto 6.
Qed.
End Qz64d.

Module Qz64e.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Import Qze1.
Definition normal_control (r:option(result 64)) : Prop :=
match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _) => True | _=>False end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition normal_cell p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->normal_control r ->memory t addr=memory s addr.
Definition returning_cell_calls allow := forall f (vs:list(panSem.v 64)) p ls rt,allow f=true ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->memory t addr=memory s addr.
Hypothesis Code:code start=guest_table.
Lemma normal_cell_loop g b:normal_cell b -> normal_cell (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E Good;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (reached_child _ _ _ _ _ _ R (while_body_run _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;first [exact(D I)|exact(D Good)]].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl t r _ E Good) (D I));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_normal_effect_body special writes allow:returning_cell_calls allow ->
(forall p,special p=true -> normal_cell p) ->
(forall a e,writes a e=true -> normal_cell (Store a e)) ->
forall p,effect_body special writes allow p=true -> normal_cell p.
Proof.
intros Env Special Stores p;induction p;cbn [effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply normal_cell_loop,IHp,Q|exact (Stores _ _ Q)].
all:intros st t r R E Good;pose proof (path_code _ _ Code _ _ R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;reflexivity];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V S)) B Good).
- destruct v;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact(D Good)|];rewrite (IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L)) E Good);exact(D I).
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
pose proof (reached_child _ _ _ _ _ _ R (branch_run _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E Good)|exact (IHp2 B _ _ _ BR E Good)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof (Env _ _ _ _ _ Q L _ _ v (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ Entry)) B) as D.
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;reflexivity].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof (Env _ _ _ _ _ A L _ _ v (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ Entry)) Run) as D.
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (eq_trans (IHp B _ _ _ (reached_child _ _ _ _ _ _ R (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body Good) D).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;reflexivity];destruct (_ && _)%bool;injection E as <- <-;reflexivity.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
End NormalEffects.
End Qz64e.

Module Qz64f.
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
Fixpoint checked_frame_control (special:prog 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
| Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true
| Seq a b|If _ a b=>checked_frame_control special allow a && checked_frame_control special allow b
| While _ b|Dec _ _ _ b=>checked_frame_control special allow b
| Call None f _|Call (Some(None,None)) f _|Call (Some(Some(Local,_),None)) f _=>allow f
| DecCall _ _ f _ b=>allow f && checked_frame_control special allow b
| _=>false end.
Section NormalEffects.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F -> Prop).
Definition normal_frame p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) ->normal_control r ->P(state_frame s) ->P(state_frame t).
Definition returning_frame_calls allow := forall f (vs:list(panSem.v 64)) p ls rt,allow f=true ->
lookup_code guest_table f vs=Some(p,(ls,rt)) ->forall s t v,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return v),t) ->P(state_frame s) ->P(state_frame t).
Hypothesis Code:code start=guest_table.
Lemma normal_frame_loop g b:normal_frame b -> normal_frame (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E Good Initial;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
destruct (negb _) eqn:Z;[|injection E as <- <-;exact Initial].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;exact Initial|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (reached_child _ _ _ _ _ _ R (while_body_run _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;first [exact(D I Initial)|exact(D Good Initial)]].
all:refine (IH (clock u) ltac:(lia) u eq_refl t r _ E Good (D I Initial));eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Lemma checked_normal_frame_control special allow:returning_frame_calls allow ->
(forall p,special p=true -> normal_frame p) ->
forall p,checked_frame_control special allow p=true -> normal_frame p.
Proof.
intros Env Special p;induction p;cbn [checked_frame_control];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply normal_frame_loop,IHp,Q].
all:intros st t r R E Good Initial;pose proof (path_code _ _ Code _ _ R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact Initial.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;exact Initial];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact Initial].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V S)) B Good Initial).
- destruct v;try discriminate Q;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact Initial.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact(D Good Initial)|];apply (IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L)) E Good);exact(D I Initial).
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;exact Initial].
pose proof (reached_child _ _ _ _ _ _ R (branch_run _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E Good Initial)|exact (IHp2 B _ _ _ BR E Good Initial)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;exact Initial].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
all:pose proof (Env _ _ _ _ _ Q L _ _ v (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ Entry)) B) as D.
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact (D Initial).
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;exact Initial].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact Initial].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;exact Initial|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
destruct o as [[| | | |v| |]|];try solve[injection E as <- <-;contradiction].
pose proof (Env _ _ _ _ _ A L _ _ v (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ Entry)) Run) as D.
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact (D Initial)];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (IHp B _ _ _ (reached_child _ _ _ _ _ _ R (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body Good (D Initial)).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;exact Initial];destruct (_ && _)%bool;injection E as <- <-;exact Initial.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;exact Initial.
Qed.
End NormalEffects.
End Qz64f.

Module Qz650.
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
Import Ast.
Import Qz64f Qz318.
Local Opaque guest_table evaluate.
Section Reach.
Context {F:Type} (mark:prog 64->bool) (allow closure:mlstring->bool)
(root:prog 64) (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Table:forallb(excluded_entry mark closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=guest_table.
Hypothesis Calls:returning_frame_calls root start P allow.
Local Abbreviation check := (checked_frame_control (fun _=>false) allow).
Lemma checked_frame_at_site target s:
check root=true ->P(state_frame start) ->reached root start target s ->mark target=true ->P(state_frame s).
Proof.
intros Checked Initial Reach Observe.
pose proof(checked_normal_frame_control root start P Code (fun _=>false) allow Calls
ltac:(intros;discriminate)) as Normal.
assert(Path:excludes_site mark closure target=true \/ (check target=true /\ P(state_frame s))).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(path_code _ _ Code _ _ Visit) as C.
destruct IH as[Closed|[Check Bound]];[left;exact(exclusion_step _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn [checked_frame_control] in Check;repeat rewrite andb_true_iff in Check.
- right;split;assumption.
- right;tauto.
- right;split;[tauto|]. eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Bound].
- destruct(negb _);right;tauto.
- left;eapply excluded_body;[exact Table|exact C|eassumption|apply Subs].
destruct kind as [[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check.
- left;eapply excluded_body;[exact Table|exact C|eassumption|apply Subs;tauto].
- right;split;assumption.
- right;split;[exact Check|]. eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Bound].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;split;[tauto|]. pose proof H as Entry;destruct H as (vs & Args & Look & Clock);rewrite C in Look.
exact(Calls _ _ _ _ _ (proj1 Check) Look _ _ _ (reached_child _ _ _ _ _ _ Visit
(bound_run _ _ _ _ _ _ _ _ _ Entry)) H0 Bound). }
destruct Path as[Closed|[_ Safe]];[pose proof(excluded_reach _ _ Table target s target s (path_code _ _ Code _ _ Reach) Closed (reached_root _ _));congruence|exact Safe].
Qed.
End Reach.
End Qz650.

Module Qz651.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qze1 Qz42 Qz318.
Local Opaque guest_table evaluate.

Fixpoint local_path_check key (callee:funname->bool) (p:prog 64) :=
match p with
| Dec name _ _ q=>negb(bool_decide(name=key)) &&local_path_check key callee q
| Seq a b=>framed key a &&local_path_check key callee a &&local_path_check key callee b
| If _ a b=>local_path_check key callee a &&local_path_check key callee b
| While _ b=>framed key b &&local_path_check key callee b
| DecCall name _ f _ q=>negb(bool_decide(name=key)) &&callee f &&local_path_check key callee q
| Call(Some(_,Some _)) _ _=>false
| Call _ f _=>callee f
|_=>true end.

Lemma checked_local_at_site {F} mark callee key root (start:state 64 F):
forallb(excluded_entry mark callee)(functions guestAst)=true ->code start=guest_table ->
local_path_check key callee root=true ->
forall target s,reached root start target s ->mark target=true ->
FLOOKUP(locals s)key=FLOOKUP(locals start)key.
Proof.
intros Table Code Checked target s Reach Observe.
assert(Path:excludes_site mark callee target=true \/
(local_path_check key callee target=true /\FLOOKUP(locals s)key=FLOOKUP(locals start)key)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(path_code _ _ Code _ _ Visit) as C.
destruct IH as[Closed|[Check Bound]];[left;exact(exclusion_step _ _ Table _ _ _ _ C Step Closed)|].
destruct Step;cbn [local_path_check] in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end.
- right;tauto.
- destruct Check as[[Fr _] Q];right;split;[exact Q|]. rewrite(framed_sound _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- left;eapply excluded_body;[exact Table|exact C|eassumption|].
destruct kind as[[dst [handler|]]|];[discriminate Check|exact Check|exact Check].
- left;eapply excluded_body;[exact Table|exact C|eassumption|tauto].
- right;split;[tauto|exact Bound].
- right;split;[cbn [local_path_check];apply andb_true_iff;tauto|].
rewrite(framed_sound _ _ (proj1 Check) _ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true) by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound] end. }
destruct Path as[Closed|[_ Eq]];[pose proof(excluded_reach _ _ Table target s target s (path_code _ _ Code _ _ Reach) Closed (reached_root _ _));congruence|exact Eq].
Qed.
End Qz651.

Module Qz652.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz31e Qz318 Qz31f Qz648.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz651 Qz61c Qz627 Qz1.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Definition union_set_call (p:prog 64) := match p with
|Call(Some(None,None)) f (Var Local k::_) =>bool_decide(f=strlit "htab_set" /\ k=strlit "dst")
|_=>false end.
Definition union_helpers:= Eval vm_compute in grow_preparation 18 [strlit "htab_item";strlit "htab_set"].
Definition union_helper f:=existsb(fun g=>bool_decide(f=g))union_helpers.
Example union_local_checked:
forallb(excluded_entry union_set_call union_helper)(functions guestAst)=true /\
local_path_check(strlit "dst")union_helper union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example union_decl:
FLOOKUP guest_table(strlit "htab_union_into")=
Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz652.

Module Qz653.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Definition union_call_name (f:mlstring) := bool_decide(f=strlit "htab_item" \/ f=strlit "htab_set").
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Local Opaque evaluate guest_table.
Section Union.
Context {F:Type} (start:state 64 F) (P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis Write:forall entry finish v,reached union_body start setter entry ->
evaluate(setter,entry)=(Some(panSem.Return v),finish) ->P(state_frame entry)->P(state_frame finish).
Lemma union_iteration_calls:returning_frame_calls union_body start P union_call_name.
Proof.
intros f vs p ls rt Allow Lookup s t v Site Run Initial.
apply bool_decide_spec in Allow as[->| ->].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item).
exact(checked_normal_frame_control union_body start P Code (fun _=>false) (fun _=>false)
ltac:(intros ff vv pp ll rr H;discriminate H) ltac:(intros p H;discriminate H)
item_body eq_refl s t _ Site Run I Initial).
- lookup_merge_table_body Lookup (function_body guestFn_htab_set). exact(Write _ _ _ Site Run Initial).
Qed.
Theorem union_iteration_reached p s: P(state_frame start) ->
reached union_body start p s ->union_set_call p=true ->P(state_frame s).
Proof.
assert(Subs:forall f,union_call_name f=true ->union_helper f=true).
{ intros f H;apply bool_decide_spec in H as[->| ->];vm_compute;reflexivity. }
apply(checked_frame_at_site union_set_call union_call_name union_helper union_body start P
(proj1 union_local_checked) Subs Code union_iteration_calls p s eq_refl).
Qed.
Theorem union_iteration_return t v: evaluate(union_body,start)=(Some(panSem.Return v),t) ->
P(state_frame start)->P(state_frame t).
Proof.
intros Run Initial;exact(checked_normal_frame_control union_body start P Code (fun _=>false)
union_call_name union_iteration_calls ltac:(intros p H;discriminate H) union_body eq_refl
start t _ (reached_root _ _) Run I Initial).
Qed.
End Union.
End Qz653.

Module Qz654.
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



Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).


Section Union.
Context {F:Type} (start:state 64 F) (tab:word 64).
Hypothesis M:mapped start.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Args:forall s,reached union_body start setter s ->
exists key value, has_word s(strlit "t")tab /\ has_word s(strlit "key")key /\
has_word s(strlit "value")value /\ w2n key+32+7<=w2n tab.






End Union.
End Qz654.

Module Qz655.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition union_args:list(exp 64):=[Var Local(strlit "dst");RField 1(Var Local(strlit "s"));RField 2(Var Local(strlit "s"))].
Definition union_write_site:prog 64:=Call(Some(None,None))(strlit "htab_set")union_args.
Definition union_args_match(xs:list(exp 64)):=match xs with
|[Var Local d;RField i (Var Local x);RField j (Var Local y)] =>
bool_decide(d=strlit "dst" /\ i=1 /\ x=strlit "s" /\ j=2 /\ y=strlit "s")
|_=>false end.
Lemma union_args_match_exact xs:union_args_match xs=true ->xs=union_args.
Proof.
destruct xs as[|a [|b [|c [|z zs]]]];try discriminate;destruct a;try discriminate;destruct v;try discriminate;
destruct b;try discriminate;destruct b;try discriminate;destruct v;try discriminate;
destruct c;try discriminate;destruct c;try discriminate;destruct v;try discriminate.
cbn [union_args_match];intro H;apply bool_decide_spec in H as[-> [-> [-> [-> ->]]]];reflexivity.
Qed.
Definition wrong_union_set(p:prog 64):=match p with
| Call(Some(None,None)) f xs=>named_setter f &&negb(union_args_match xs)
| Call _ f _|DecCall _ _ f _ _=>named_setter f
|_=>false end.
Example union_set_arguments_checked:
forallb(excluded_entry wrong_union_set union_helper)(functions guestAst)=true /\
excludes_site wrong_union_set union_helper union_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma only_union_set p args: calls_here p (strlit "htab_set")args ->wrong_union_set p=false ->
p=union_write_site /\ args=union_args.
Proof.
destruct p;cbn [calls_here];try contradiction;intros [-> ->] Safe.
- destruct o as [[[[k nm]|][h|]]|];cbn [wrong_union_set named_setter] in Safe;try discriminate Safe.
change(negb(union_args_match args)=false) in Safe.
apply negb_false_iff,union_args_match_exact in Safe;subst;auto.
- discriminate Safe.
Qed.
Local Opaque evaluate guest_table.
Theorem union_setter_arguments {F} (start entry:state 64 F) tab:
code start=guest_table ->has_word start(strlit "dst")tab ->reached union_body start setter entry ->
exists caller key val, reached union_body start union_write_site caller /\
has_word entry(strlit "t")tab /\has_word entry(strlit "key")key /\has_word entry(strlit "value")val /\
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
state_frame entry=state_frame caller.
Proof.
intros Code Dst Reach.
destruct(reached_incoming setter_header (fun _=>false) named_setter (proj1 setter_incoming_checked)
(proj2 setter_incoming_checked) union_body start entry setter Code eq_refl eq_refl Reach eq_refl)
as (site & caller & At & Edge & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
destruct(only_union_set site args Here (excluded_reach _ _ (proj1 union_set_arguments_checked)
_ _ _ _ Code (proj2 union_set_arguments_checked) At)) as [-> ->].
pose proof(checked_local_at_site union_set_call union_helper (strlit "dst") union_body start
(proj1 union_local_checked) Code (proj2 union_local_checked) _ _ At eq_refl) as Pres.
destruct Enter as (vals & Args & Lookup & Clock);rewrite(path_code _ _ Code _ _ At) in Lookup.
destruct(setter_lookup_words vals ls rt Lookup) as(d & key & val & -> & T & K & V).
assert(D:eval caller(Var Local(strlit "dst"))=Some(ValWord tab)).
{ change(FLOOKUP(locals caller)(strlit "dst")=Some(ValWord tab));rewrite Pres;exact Dst. }
cbn [union_args extra.OPT_MMAP] in Args;rewrite D in Args.
destruct(eval caller(RField 1(Var Local(strlit "s")))) eqn:Key;[|discriminate Args].
destruct(eval caller(RField 2(Var Local(strlit "s")))) eqn:Val;[|discriminate Args].
cbn in Args;injection Args as <- -> ->. exists caller,key,val;repeat split;assumption.
Qed.
End Qz655.

Module Qz656.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import Qz327 Qz328 Qz32a Qz2ea Qzf7 Qze7 Qze3.
Fixpoint scope_route (ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=
match ds with []=>True|_::rest=>let m:=path_mark rest mark in
excludes_site(disallowed_parent m(immediate_mark m))(fun _=>true)scope=true /\m scope=false /\
scope_route rest mark scope end.
Theorem recover_scoped_route {F} ds mark body goal scope (initial start last:state 64 F):
unique_route ds mark body goal ->scope_route ds mark scope ->code initial=guest_table ->
reached Qz1e.entry_call initial scope start ->reached scope start goal last ->
exists entry,reached scope start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Scope C Enter R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route] in H;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as (((D & P) & Only & _ & _) & Tail).
destruct Scope as(Allowed & Off & Rest).
destruct(IH b Tail Rest C Enter R) as(u & At & Steps).
pose proof(path_code _ _ C _ _ Enter) as Code.
destruct(reached_incoming _ _ _ D P scope start u b Code Allowed Off At (unique_mark _ _ _ _ Tail))
as(parent & x & Site & Run & [Match|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Enter Site) Match) as In.
rewrite Only in In;destruct In as[<-|[]]. exists x;split;[exact Site|exists b,u;auto].
Qed.
End Qz656.

Module Qz657.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Definition item_binding:=match function_body guestFn_htab_union_into with
|Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))=>b|_=>Skip end.
Definition item_route:=[binding_tail;seq_first;conditional_yes].
Definition union_exact_set(p:prog 64):=match p with
|Call(Some(None,None)) f args=>named_setter f &&union_args_match args|_=>false end.
Example item_write_route:unique_route item_route union_exact_set item_binding union_write_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition item_seq:=match item_binding with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition item_if:=match item_seq with Seq b _=>b|_=>Skip end.
Definition item_guard:=match item_if with If g _ _=>g|_=>Const(n2w 0) end.
Definition item_advance:=match item_seq with Seq _ a=>a|_=>Skip end.
Lemma binding_shape:item_binding=DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_seq.
Proof. reflexivity. Qed.
Lemma item_shape:item_seq=Seq item_if item_advance.
Proof. reflexivity. Qed.
Lemma guard_shape:item_if=If item_guard union_write_site Skip.
Proof. reflexivity. Qed.
Example item_decl:FLOOKUP guest_table(strlit "htab_item")=
Some([(strlit "t",One);(strlit "ordinal",One)],(item_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Import Qz656.
Theorem scoped_key_from_item {F} scope (initial start caller:state 64 F) key:
code initial=guest_table ->reached Qz1e.entry_call initial scope start ->
scope_route item_route union_exact_set scope ->reached scope start union_write_site caller ->
eval caller(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->
exists x entry finish ret, (exists ls rt,Qz81.entry_call x (strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")] item_body ls rt /\ entry=set_locals ls(dec_clock x)) /\
reached scope start item_binding x /\
reached scope start item_body entry /\
evaluate(item_body,entry)=(Some(panSem.Return ret),finish) /\
caller=set_var(strlit "s")ret(set_locals(locals x)finish) /\
(exists flag,eval caller item_guard=Some(ValWord flag) /\ flag<>n2w 0).
Proof.
intros C0 Entered Scope At Key;pose proof(path_code _ _ C0 _ _ Entered) as Code.
destruct(recover_scoped_route _ _ _ _ _ _ _ _ item_write_route Scope C0 Entered At) as(x & X & p & y & A & Bind & q & z & B & SeqStep & u & last & C & IfStep & Id & End).
change(Some item_seq=Some p) in A;injection A as <-.
change(Some item_if=Some q) in B;injection B as <-.
change(Some union_write_site=Some u) in C;injection C as <-;subst last.
rewrite guard_shape in IfStep;inversion IfStep;subst.
rewrite item_shape in SeqStep;inversion SeqStep;subst.
rewrite binding_shape in Bind;inversion Bind;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick);
unfold lookup_code in Look;rewrite (path_code _ _ Code _ _ X),item_decl in Look;
destruct(_ && _)%bool in Look;discriminate Look end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof H as Enter;
destruct H as(vs & Args & Look & Tick);unfold lookup_code in Look;
rewrite(path_code _ _ Code _ _ X),item_decl in Look;destruct(_ && _)%bool in Look;[injection Look as Eq EqLs EqSh;subst body|discriminate Look] end.
exists x,(set_locals ls(dec_clock x)),u,val;split;[do 2 eexists;split;[exact Enter|reflexivity]|].
split;[exact X|split;[eapply reached_child;[exact X|rewrite binding_shape;eapply bound_run;exact Enter]|]].
split;[exact H9|split;[reflexivity|exists w;split;[exact H5|]]].
intro Z;subst w;discriminate H4.
Qed.
End Qz657.

Module Qz658.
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
Import Qz1 Qz5 Qz3 Qz4a Qz54 Qz67 Qz153 Qz184 Qz150 Qz152 Qz4d Qz14a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation item_body := (function_body guestFn_htab_item).
Definition item_leaf_tail:=match item_body with Seq _ q=>q|_=>Skip end.
Definition item_leaf_address:exp 64:=Op Add [table_arg 48;Panop Mul[Var Local(strlit "ordinal");Const(n2w 8)]].
Lemma item_ordinal_read {F} (s:state 64 F) tab ord index leaf:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->forall v,
eval s(panLang.Load One item_leaf_address)=Some v ->v=ValWord leaf.
Proof.
intros T I [D O] Cell v L.
pose proof(header_read_at s tab 48 ord T D O) as Read.
assert(A:eval s item_leaf_address=Some(ValWord(order_slot ord index))).
{ unfold item_leaf_address;cbn [eval extra.OPT_MMAP];rewrite Read,I.
change(Some(ValWord(ord+((index*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot ord index)));
rewrite(proj1 WORD_ADD_0);reflexivity. }
cbn [eval] in L;rewrite A in L;cbn [ValWord mem_load mem_load_f is_wf_shape] in L.
destruct(classical_dec _) in L;[rewrite Cell in L;injection L as <-;reflexivity|discriminate L].
Qed.
Theorem item_tail_key {F} (s t:state 64 F) tab keys stride ord index leaf ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 32 keys ->leaf_table_slot s tab 8 stride ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct [ValWord(n2w 1);ValWord(keys+leaf*stride)%w;v].
Proof.
intros T I [KD KC] [SD SC] O Cell Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(vl & u & L & E & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl) in L.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl L) as ->.
set(a:=set_var(strlit "leaf")(ValWord leaf)s) in *.
assert(Ta:has_word a(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ E) as(vs & u2 & S & E2 & ->).
change(eval a(table_arg 8)=Some vs) in S.
rewrite(header_read_at a tab 8 stride Ta SD SC) in S;injection S as <-.
set(b:=set_var(strlit "stride")(ValWord stride)a) in *.
assert(Tb:has_word b(strlit "t")tab) by(apply bind_other;[discriminate|exact Ta]).
assert(Lb:has_word b(strlit "leaf")leaf) by(apply bind_other;[discriminate|apply bind_same]).
assert(Sb:has_word b(strlit "stride")stride) by apply bind_same.
destruct(returned_decl _ _ _ _ _ _ _ E2) as(vk & u3 & K & E3 & ->).
change(eval b(Op Add [table_arg 32;Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]])=Some vk) in K.
cbn [eval extra.OPT_MMAP] in K;rewrite(header_read_at b tab 32 keys Tb KD KC),Lb,Sb in K.
change(Some(ValWord(keys+((leaf*stride)+n2w 0))%w)=Some vk) in K;rewrite(proj1 WORD_ADD_0) in K;injection K as <-.
destruct(returned_decl _ _ _ _ _ _ _ E3) as(v & u4 & V & R & ->).
rewrite evaluate_eqn in R;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
exists v;reflexivity.
Qed.

Definition item_guard_expr:=Cmp NotLower (Var Local(strlit "ordinal")) (table_arg 24).
Definition empty_item:panSem.v 64:=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)].
Definition no_item:prog 64:=panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]).
Theorem item_return_cases {F} (s t:state 64 F) tab index count ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->leaf_table_slot s tab 24 count ->
evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ (w2n index<w2n count /\evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t)).
Proof.
intros T I [D C] E;change(evaluate(Seq(If item_guard_expr no_item Skip)item_leaf_tail,s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
unfold item_guard_expr in E;cbn [evaluate_body eval] in E;rewrite I,(header_read_at _ _ _ _ T D C) in E.
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n index)(w2n count)) as[In|Out];
cbn [negb] in E.
- change(evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t)) in E || idtac.
rewrite ?(evaluate_eqn Skip) in E;right;auto.
- change(evaluate(no_item,s)=(Some(panSem.Return ret),t)) in E || idtac.
rewrite ?(evaluate_eqn no_item) in E;cbn [no_item evaluate_body eval extra.OPT_MMAP] in E.
change((Some(panSem.Return empty_item),empty_locals s)=(Some(panSem.Return ret),t)) in E.
injection E as <- _;left;reflexivity.
Qed.
End Qz658.

Module Qz659.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import list.
Import asm.
Import Qzef Qz657 Qz656 Qz655 Qz1e Qz658 Qze3.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition binds_item(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "htab_item")|_=>false end.
Example item_scope_layout:
scope_route item_route union_exact_set union_body /\
forallb(excluded_entry binds_item union_helper)(functions guestAst)=true /\
local_path_check(strlit "src")union_helper union_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma item_call_words {F} (x:state 64 F) ls rt src:
code x=guest_table ->has_word x(strlit "src")src ->Qz81.entry_call x(strlit "htab_item")
[Var Local(strlit "src");Var Local(strlit "i")]item_body ls rt ->
exists i,FLOOKUP ls(strlit "t")=Some(ValWord src) /\FLOOKUP ls(strlit "ordinal")=Some(ValWord i).
Proof.
intros C Src (vals & Args & Look & Clock);cbn [extra.OPT_MMAP eval] in Args;rewrite Src in Args.
destruct(FLOOKUP(locals x)(strlit "i")) as[v|] eqn:Idx in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite C,item_decl in Look;destruct(_ && _)%bool eqn:Good in Look;[|discriminate Look].
injection Look as <- <-;apply andb_true_iff in Good as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh;subst;match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of v |- _=>destruct(shaped_one v(eq_sym H)) as(i & ->) end.
eexists;split;reflexivity.
Qed.
End Qz659.

Module Qz65a.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import list.
Import asm.
Import Qzef Qz657 Qz656 Qz655 Qz1e Qz658 Qze3.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz659 Qz4a Qz67 Qz153 Qz184.
Local Opaque evaluate guest_table.
Definition classified_rows {F} (s:state 64 F) tab (accept:word 64 -> Prop) :=
exists count,leaf_table_slot s tab 24 count /\ forall index,w2n index<w2n count ->
exists keys stride ord leaf,leaf_table_slot s tab 32 keys /\leaf_table_slot s tab 8 stride /\
leaf_table_slot s tab 48 ord /\memory s(order_slot ord index)=Word leaf /\accept (keys+leaf*stride)%w.
Theorem classified_item_return {F}(s t:state 64 F) tab index accept ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
classified_rows s tab accept ->evaluate(item_body,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/ exists key value,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;value] /\
accept key.
Proof.
intros T I (count & C & Rows) Run;destruct(item_return_cases _ _ _ _ _ _ T I C Run) as [E|(In & Body)];
[now left|right]. destruct(Rows index In)as(keys & stride & ord & leaf & K & S & O & Read & Fits).
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I K S O Read Body) as(v & E).
do 2 eexists;split;[exact E|exact Fits].
Qed.

Theorem classified_union_operands {F}(initial start entry:state 64 F) src dst accept:
code initial=guest_table ->reached Qz1e.entry_call initial union_body start ->
has_word start(strlit "src")src ->has_word start(strlit "dst")dst ->reached union_body start setter entry ->
classified_rows entry src accept ->
exists key value,has_word entry(strlit "t")dst /\has_word entry(strlit "key")key /\
has_word entry(strlit "value")value /\ accept key.
Proof.
intros C Scope Src Dst At Placed;pose proof(path_code _ _ C _ _ Scope) as Code.
destruct(union_setter_arguments start entry dst Code Dst At) as(caller & key & value & Site & T & K & V & Project & Frame).
destruct(scoped_key_from_item _ initial start caller key C Scope (proj1 item_scope_layout) Site Project)
as(x & en & finish & ret & (ls & rt & Enter & ->) & X & En & Run & -> & flag & Flag & Nonzero).
pose proof(checked_local_at_site binds_item union_helper (strlit "src") union_body start
(proj1(proj2 item_scope_layout)) Code (proj2(proj2 item_scope_layout)) item_binding x X eq_refl) as Eq.
assert(Sx:has_word x(strlit "src")src) by(unfold has_word;rewrite Eq;exact Src).
destruct(item_call_words x ls rt src (path_code _ _ Code _ _ X) Sx Enter) as(i & Tab & Ord).
pose proof(read_only_observation (fun s:state 64 F=>s)(fun _=>false)
ltac:(intros f H;discriminate H) item_body eq_refl _ _ _ (path_code _ _ Code _ _ En) Run) as Fr.
assert(P:classified_rows(set_locals ls(dec_clock x))src accept).
{ change(classified_rows(state_frame(set_locals ls(dec_clock x)))src accept).
change(classified_rows(state_frame entry)src accept) in Placed.
rewrite Frame in Placed;change(classified_rows(state_frame finish)src accept) in Placed.
rewrite <-Fr;exact Placed. }
destruct(classified_item_return (set_locals ls(dec_clock x)) finish src i accept ret Tab Ord P Run) as[->|(other & v & -> & Fits)].
- change(eval (set_var(strlit "s")empty_item(set_locals(locals x)finish))
(Cmp NotEqual (RField 0(Var Local(strlit "s"))) (panLang.Const(n2w 0)))=Some(ValWord flag)) in Flag;cbn [eval set_var set_locals locals empty_item] in Flag;rewrite FLOOKUP_UPDATE in Flag.
injection Flag as <-;exfalso;apply Nonzero;reflexivity.
- cbn [eval set_var set_locals locals] in Project;rewrite FLOOKUP_UPDATE in Project;injection Project as <-.
exists other,value;repeat split;assumption.
Qed.
End Qz65a.

Module Qz65b.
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
Section Union.
Context {F:Type} (initial start:state 64 F) (src dst:word 64).
Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1e.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.








End Union.
End Qz65b.

Module Qz65c.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz17e Qz560 Qz505 Qz521 Qz52c.
Import Qz566.
Import Qz56a Qz56b.
Theorem grow_call_order_cells {F} (s t:state 64 F) tab heap old cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
gas_cell s tab 48=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+8*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
exists nodes,gas_cell t tab 48=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall i,w2n i<=cap ->memory t(order_slot nodes i)=memory s(order_slot old i).
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Old Al Lo Hi Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grown_table_preserves_order_slots entry u tab heap old cap stride _ C eq_refl Hp Low Lim D Cap Ds S Old Al Lo Hi Fit Large R).
Qed.
Lemma grow_call_preserves_root {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) ->gas_cell t tab 56=gas_cell s tab 56.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(growth_root_header entry u tab heap cap stride 56 _ eq_refl C eq_refl Hp Low Lim D Cap Ds S Fit Large R).
Qed.
End Qz65c.

Module Qz65d.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz639 Qz562 Qz505.
Import Qz65c Qz521 Qz569.
Theorem growing_allocator_contents {F} (s t:state 64 F) tab heap old order idx cap stride ret:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,gas_cell t tab 40=Word nodes /\gas_cell t tab 48=Word ord /\
aligned 3 nodes /\aligned 3 ord /\w2n heap<=w2n nodes /\array_ranges tab nodes ord (2*cap) /\
gas_cell t tab 56=gas_cell s tab 56 /\
(forall i lane,w2n i<=cap ->lane<4 ->memory t(node_field_word nodes i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane)))) /\forall j,w2n j<=cap ->memory t(order_slot ord j)=memory s(order_slot order j).
Proof.
intros Code R Old OldOrd T Head Hp Lim Al AO Size Grow Fit Large Run.
pose proof R as (Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap) by lia.
assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).

destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(grow_call_node_cells two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia) Fit Large Guard) as (copied & Ptr & AN & Above & Copy).
destruct(grow_call_order_cells two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia) ltac:(lia) Fit Large Guard) as (slots & OPtr & AOrd & _ & OrdCopy).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in OPtr;injection OPtr as <-.
pose proof R2 as (Lo2 & NR2 & OR2).
pose proof(finish_node_footprint u finish tab idx ret Tu Slot End) as Keep.
assert(Header:forall f,f<64 ->gas_cell finish tab f=gas_cell u tab f).
{ intros f SmallF;unfold gas_cell;apply Keep;intro Eq;apply offset_equal in Eq;[lia|change(f<18446744073709551616);lia|reflexivity]. }
exists nodes,ord;split;[change(gas_cell finish tab 40=Word nodes);rewrite Header by lia;exact NP|].
split;[change(gas_cell finish tab 48=Word ord);rewrite Header by lia;exact OP|].
split;[exact AN|split;[exact AOrd|split;[exact Above|split;[exact R2|]]]].
split;[change(gas_cell finish tab 56=gas_cell two tab 56);rewrite Header by lia;exact(grow_call_preserves_root two u tab heap cap stride Code T2 H Low Lim Fit Large Guard)|split].
- intros i lane I L;change(memory finish(node_field_word nodes i(n2w(8*lane)))=memory two(node_field_word old i(n2w(8*lane)))).
rewrite Keep;[exact(Copy i lane I L)|intro Eq;apply(f_equal w2n) in Eq;rewrite array_field_address,!frame_slot_offset in Eq by(pose proof(w2n_lt ord);lia);lia].
- intros j J;change(memory finish(order_slot ord j)=memory two(order_slot order j)).
rewrite Keep;[exact(OrdCopy j J)|intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned ord j (2*cap) OR2 ltac:(lia)),frame_slot_offset in Eq by(pose proof(w2n_lt nodes);lia);lia].
Qed.
End Qz65d.

Module Qz65e.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56c Qz151 Qz153 Qz558 Qz559.
Theorem relocate_staged_leaf {F} (s t:state 64 F) tab old prior nodes order root bytes pos nl cap live tag p n d:
mapped t ->sourceBase<=w2n nodes ->aligned 3 nodes ->array_ranges tab nodes order (2*cap) ->
memaddrs t=memaddrs s ->gas_cell t tab 56=gas_cell s tab 56 ->
(forall i k,w2n i<=cap ->k<4 ->memory t(node_field_word nodes i(n2w(8*k)))=memory s(node_field_word old i(n2w(8*k)))) ->
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot prior j)) ->
w2n nl<=cap ->w2n(pos+n2w 1)%w<=cap ->
staged_leaf_index s tab old prior root bytes pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
staged_leaf_index t tab nodes order root bytes pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n.
Proof.
intros M Base Al (Lo & NR & OR) Dom H Copy OC BL Count ((D & Root) & Tree & (Tag & DT) & Back & Entries) Par.
change(w2n heap_limit) with 2952790016 in OR;pose proof Tree as (_ & _ & B & _).
assert(Domain:forall i k,w2n i<=cap ->k<4 ->memaddrs t(node_field_word nodes i(n2w(8*k)))).
{ intros i k Ix K;rewrite(proj2 M);apply heap_word_access;rewrite array_field_address.
- rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);change(w2n nodes+8*(4*w2n i+k)<2952790016);lia.
- apply aligned_iff;rewrite frame_slot_offset by(pose proof(w2n_lt order);lia).
apply aligned_iff in Al;change(w2n nodes mod 8=0) in Al;change((w2n nodes+8*(4*w2n i+k)) mod 8=0);lia. }
assert(Tr:rollback_tree t nodes root(bytes*n2w 8)%w cap live tag).
{ apply(rollback_tree_lane_transfer s t old nodes root _ cap live tag Tree).
intros i off L In;assert(Ix:w2n i<=cap) by exact(B i L).
assert(Lane:exists k,off=8*k /\ k<4).
{ destruct In as [<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as (k & -> & K);split;[exact(Copy i k Ix K)|intros _;exact(Domain i k Ix K)]. }
split.
- split;[split;[rewrite Dom;exact D|rewrite H;exact Root]|split].
+ destruct Tr as (O & Top & Bound & Parents);split;[exact O|split;[exact Top|split]].
* intros i L;specialize(Bound i L);lia.
* intros i L Leaf;destruct(Parents i L Leaf) as (Ord & Parent);split;[lia|].
intros Diff;destruct(Parent Diff) as (V & Internal & Grand);split;[exact V|split;[exact Internal|lia]].
+ split;[split;[unfold node_link;change 24 with (8*3);rewrite Copy by lia;exact Tag|exact(Domain nl 3 BL ltac:(lia))]|].
split;[unfold node_link;change 16 with (8*2);rewrite Copy by lia;exact Back|].
intros j J;destruct(Entries j J) as (i & Val & L);exists i;split;[rewrite OC by lia;exact Val|exact L].
- destruct Par as [R|(V & Cut & Edge)];[left;exact R|right;split;[exact V|split;[exact Cut|]]].
pose proof(Copy p 1 (B p V) ltac:(lia)) as Left;pose proof(Copy p 2 (B p V) ltac:(lia)) as Right.
change(8*1) with 8 in Left;change(8*2) with 16 in Right;unfold recorded_edge,node_link in *;rewrite Left,Right;exact Edge.
Qed.
End Qz65e.

Module Qz65f.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Theorem growing_staged_allocator {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,insertion_table_layout t tab heap nodes ord count size stride (2*cap) /\
staged_leaf_index t tab nodes ord root(n2w size)pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n.
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End [Greater Bound] BL Fit Large Run.
destruct Lay as (R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as (Lo & NR & OR).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 N) (proj2 O) T Head Hp Lim Al AO End Greater Fit Large Run) as (nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relocate_staged_leaf s t tab old order nn oo root(n2w size)pos nl cap live tag p n d (mapped_preserved _ _ _ _ Run M) ltac:(lia) AN R2 Dom Root Copy OC BL P Stage Par) as (Stage2 & Par2).
assert(Slots:growth_leaf_slots s tab size count).
{ split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n heap_limit) with 2952790016 in Lim.
destruct(grown_node_table_layout s t tab heap idx size stride count cap ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Slots (conj Greater Bound) ltac:(lia) Width ltac:(change(dimword 64) with 18446744073709551616;nia) Run)
as (nodes & ord & stop & Layout & _).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(unused_allocation_header s t tab heap idx cap stride ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run))|exists nodes,ord;auto].
Qed.
End Qz65f.

Module Qz660.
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
Import Qz527 Qz151.
Import Qz54c Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz574 Qz18a Qz182 Qz54.




Import Qz54a Qz572 Qz577 Qz581 Qz549.
Import Qz54d Qz51e.
Import Qz585.
Import Qz592 Qz56c.
Lemma move_staged_key_facts {F G}(s:state 64 F)(t:state 64 G) old nodes bits live tag stored copied n witness d nl key side:
ordered_nodes s old bits live tag ->ordered_nodes t nodes bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t old nodes bits live tag ->
(forall i q,(live i \/i=nl) ->w2n q<w2n bits ->key_bit t(copied i)q=key_bit s(stored i)q) ->
key_bit t key d=key_bit s key d ->
staged_key_facts s old bits live tag stored n witness d nl key side ->
staged_key_facts t nodes bits live tag copied n witness d nl key side.
Proof.
intros Old New Sub Small Links Stable External (Facts & Query & Copied & Prior).
pose proof(move_split_key_facts s t old nodes bits live tag stored copied n witness d side Old New Sub Small Links
(fun i q L _ B=>Stable i q (or_introl L) B) Facts) as Part.
destruct Facts as(Path & _).
assert(Witness:live witness) by(exact(proj1(transport_descendant s s old old bits live tag Old n witness ltac:(intros i b _ _;reflexivity) Path Sub))).
split;[exact Part|split;[exact(eq_trans External Query)|split]].
- rewrite(Stable nl d (or_intror eq_refl) Small);exact Copied.
- intros q Before;rewrite(Stable nl q (or_intror eq_refl) ltac:(lia)),(Stable witness q (or_introl Witness) ltac:(lia));exact(Prior q Before).
Qed.
End Qz660.

Module Qz661.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz639 Qz562 Qz505.
Import Qz65c Qz521 Qz569.
Import Qz53c Qz581 Qz637 Qz63b Qz536 Qz549 Qz635.
Lemma heap_key_byte_not_header (tab heap nodes:word 64) cap stride size (i q:word 64):
w2n tab+88<=w2n heap ->w2n heap+(2*cap+1)*stride<=w2n nodes ->size<=stride ->w2n i<=cap ->w2n q<size*8 ->
byte_align(slot_address heap i stride+n2w(w2n q/8))%w<>(tab+n2w 64)%w.
Proof.
intros Low End Width Bound Q Eq;set(j:=w2n q/8) in *;assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(P:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
pose proof(w2n_lt nodes) as Limit.
assert(Slot:w2n(slot_address heap i stride)=w2n heap+w2n i*stride) by(unfold slot_address;apply byte_offset_value;nia).
apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n(slot_address heap i stride+n2w j)%w) with (w2n(byte_offset(slot_address heap i stride)j)) in Eq.
rewrite byte_offset_value in Eq by nia;rewrite Slot,(frame_slot_offset tab 64) in Eq by lia;change((w2n heap+w2n i*stride+j)/8*8=w2n tab+64) in Eq;lia.
Qed.
Lemma grown_call_key_bit {F}(s t:state 64 F) tab heap keys cap stride lanes size :
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->
sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n heap_limit ->aligned 3 keys ->aligned 3 heap ->gas_cell s tab 32=Word keys ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->key_bit t(slot_address heap i stride)q=key_bit s(slot_address keys i stride)q.
Proof.
intros Str Width M T (Hp & Dc & Cap & Ds & St) Base Low SrcEnd Lim Ak Ah Keys Fit Large E;pose proof(proj1 M) as Code.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
exact(grown_table_preserves_key_bits en mid tab heap keys cap stride lanes size ret Str Width M eq_refl Hp Base Low SrcEnd Lim Ak Ah Dc Cap Ds St Keys Fit Large Body).
Qed.
Theorem growing_node_key_bit {F}(s t:state 64 F) tab heap keys idx cap stride lanes size ret :
stride=8*lanes ->size<=stride ->mapped s ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->
heap_ptr_at s heap ->sourceBase<=w2n keys ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n heap ->
w2n heap<=w2n heap_limit ->aligned 3 keys ->aligned 3 heap ->gas_cell s tab 32=Word keys ->
cap<w2n idx ->growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
forall i q,w2n i<=cap ->w2n q<size*8 ->key_bit t(slot_address heap i stride)q=key_bit s(slot_address keys i stride)q.
Proof.
intros Str Width M T Head Hp Base Header SrcEnd Lim Ak Ah Keys Grow Fit Large Run;pose proof(proj1 M) as Code.
assert(Low:w2n tab+88<=w2n heap) by lia;assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & _ & _ & KeyEnd & _) & _) & _).
pose proof(grown_call_key_bit two u tab heap keys cap stride lanes size Str Width M T2 H Base Header SrcEnd Lim Ak Ah Keys Fit Large Guard) as Copied.
intros i q I Q;transitivity(key_bit u(slot_address heap i stride)q);[|exact(Copied i q I Q)].
change(key_bit finish(slot_address heap i stride)q=key_bit u(slot_address heap i stride)q).
unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ End);apply(finish_node_footprint u finish tab idx ret Tu Slot End).
apply(heap_key_byte_not_header tab heap nodes cap stride size i q Low KeyEnd Width I Q).
Qed.
End Qz661.

Module Qz662.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz65f Qz660 Qz661 Qz592 Qz585 Qz581 Qz549 Qz536 Qz53c.
Import Qz378 Qz63b Qz63a Qz63e.
Definition query_words(key:word 64)(size:N):footprint:=fun a=>exists j,j<size /\a=byte_align(byte_offset key j).
Definition allocated_query (tab heap key:word 64)(size:N):=
forall a,query_words key size a ->w2n a+8<=w2n heap /\outside_array a tab 88.
Lemma query_cell_address key size j:
w2n key+size<=dimword 64 ->j<size ->w2n(byte_align(byte_offset key j))=(w2n key+j)/8*8.
Proof. intros;unfold byte_align;rewrite w2n_align,byte_offset_value by lia;reflexivity. Qed.
Lemma query_below_header (tab heap key:word 64) size:
w2n key+size+7<=w2n tab ->w2n tab<=w2n heap ->allocated_query tab heap key size.
Proof.
intros B H a (j & J & ->);rewrite (query_cell_address key size j) by(pose proof(w2n_lt tab);lia).
unfold outside_array;rewrite (query_cell_address key size j) by(pose proof(w2n_lt tab);lia).
split;[lia|left;lia].
Qed.


Lemma allocating_node_preserves_query {F}(s t:state 64 F) tab heap cap stride next ret key size d:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
allocated_query tab heap key size ->w2n d/8<size ->key_bit t key d=key_bit s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run Foot J.
unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(node_allocation_outside s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run).
all:destruct(Foot (byte_align(byte_offset key(w2n d/8)))(ex_intro _ (w2n d/8)(conj J eq_refl))) as(Below & Apart).
- exact Below.
- intros off O Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by
(unfold growth_header_offset in O;pose proof(w2n_lt heap);intuition subst;lia).
unfold growth_header_offset in O;unfold outside_array in Apart;change
(w2n(byte_align(byte_offset key(w2n d/8)))=w2n tab+off) in Eq;intuition subst;lia.
Qed.
End Qz662.

Module Qz663.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz65f Qz660 Qz661 Qz592 Qz585 Qz581 Qz549 Qz536 Qz53c.
Import Qz378 Qz63b Qz63a Qz63e.
Import Qz521 Qz662 Qz634 Qz54b Qz54a.
Definition disjoint_table_query (tab keys nodes ord:word 64) cap stride key size :=
(w2n key+size<=w2n keys \/ w2n keys+(cap+1)*stride<=w2n key) /\
forall a,query_words key size a ->
outside_array a tab 88 /\outside_array a keys((cap+1)*stride) /\
outside_array a nodes((cap+1)*32) /\outside_array a ord((cap+1)*8).
Lemma query_before_arrays {F}(s:state 64 F) tab keys nodes ord pos size stride cap key:
insertion_table_layout s tab keys nodes ord pos size stride cap ->
allocated_query tab keys key size ->w2n key+size<=w2n keys ->
disjoint_table_query tab keys nodes ord cap stride key size.
Proof.
intros ((Low & NR & OR) & K & KR & _) Foot End;split;[left;exact End|].
intros a Read;destruct(Foot a Read) as(B & H);split;[exact H|].
split;[left;lia|split;left;lia].
Qed.
Lemma region_byte_addresses tab keys nodes ord cap stride key size:
array_ranges tab nodes ord cap ->disjoint_table_query tab keys nodes ord cap stride key size ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in
outside_array a keys((cap+1)*stride) /\away_from_links tab nodes cap a /\
forall i,w2n i<=cap ->a<>order_slot ord i.
Proof.
intros R (_ & All) j J a;destruct(All a(ex_intro _ j(conj J eq_refl))) as(H & K & N & O).
pose proof R as(Low & NR & OR);split;[exact K|split;[split|]].
- intros off B E;apply(f_equal w2n) in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt nodes);lia);destruct H;lia.
- intros i off I B E;apply(f_equal w2n) in E;assert(S:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia) I ltac:(lia)),S in E;destruct N;lia.
- intros i I E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ OR I) in E;destruct O;lia.
Qed.
Theorem leaf_preserves_disjoint_query {F}(s t:state 64 F) tab next size stride keys nodes ord pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes ord pos size stride cap ->
disjoint_table_query tab keys nodes ord cap stride key size ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Bound Pos Layout Apart Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(region_byte_addresses tab keys nodes ord cap stride key size (proj1 Layout) Apart j J)
as(K & (H & N) & O).
pose proof Layout as(_ & _ & _ & _ & W & _).
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
apply(unused_leaf_write_exclusions s t tab next size stride keys nodes ord pos cap value ret M T V Head Bound Pos Layout Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n next*stride \/ w2n keys+w2n next*stride+size<=w2n(byte_align(byte_offset key j))).
destruct K as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Bound);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- intros(off & In & Eq);apply(N next off Bound ltac:(cbn [List.In] in In;lia));exact Eq.
- apply O;lia.
- apply H;lia.
- apply H;lia.
Qed.
End Qz663.

Module Qz664.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Import Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.
Import Qz535 Qz660 Qz502 Qz594 Qz595.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz189 Qz597 Qz50f Qz551 Qz59a Qz5a0 Qz59f.
Import Qz663.
Theorem initialize_region_split {F}(s t:state 64 F) tab keys nodes order size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
leaf_array_layout s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->live n ->
w2n d<w2n bits ->staged_key_facts s nodes bits live tag stored n witness d nl key side ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "n")ni ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\initialized_split t tab keys nodes order root size stride pos ni nl n p d cap live tag /\
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Stage Par Fresh Dist BL Sub Small Facts Room Width Sep Fit Id T Bit Run.
destruct(initialized_split_after_alloc s t tab keys nodes order root size stride pos ni nl n p d cap live tag ret Lay Stage Par Fresh Dist BL Id T Bit Run) as(Ret & Result).
split;[exact Ret|split;[exact Result|]].
pose proof Lay as(Range & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Result as(_ & (_ & (Tree2 & _) & _) & _).
destruct(initialize_internal_frame s t tab nodes order ni cap d ret Range BI Id T Bit Ns Run) as(_ & _ & _ & Other & _).
destruct(initialize_internal_effect s t tab nodes ni d ret T Id Bit Ns Run) as(_ & _ & Writes).
assert(Bytes:forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a).
{ intros a (_ & Nodes);apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Writes,initialized_word_elsewhere;[reflexivity|].
intros(off & In & Eq);apply(Nodes ni off BI ltac:(cbn [List.In] in In;lia));exact Eq. }
assert(BoundD:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t nodes nodes bits live tag stored stored n witness d nl key side Tree Tree2 Sub Small).
- intros i b V _;unfold node_word;destruct b;rewrite Other;try reflexivity;try apply Bounds;try exact V;try solve[intro E;apply Fresh;rewrite <-E;exact V|lia].
- intros i q Valid B;assert(I:w2n i<=cap) by(destruct Valid as[V| ->];[apply Bounds;exact V|exact BL]).
unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Range);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia.
- unfold key_bit;rewrite Bytes;[reflexivity|].
exact(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Range Sep (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia)))).
- exact Facts.
Qed.

Theorem publish_region_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size(pos+n2w 1)%w cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored (Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16) NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(node_word s nodes nl 16)<=cap) by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(general_splice_indexed s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run) as Done.
pose proof Layout as (Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as (Ordered & _ & Bounds & _);pose proof Done as (_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as (Hdr & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:size*8<dimword 64) by(change(dimword 64) with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap) by(destruct Parent as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Parent as [(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->recorded_edge s nodes p n) by(intro V;destruct Parent as [(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
change(away_from_links tab nodes cap(byte_align(byte_offset(stored i)j)));apply(key_byte_away _ _ _ _ _ Ranges);lia. }
assert(Away:away_from_links tab nodes cap(split_byte_cell key d)).
{ pose proof(proj1(proj2(Ordered n Sub))) as Bound;change(w2n(tag n)<=w2n bits) in Bound.
assert(B:w2n d/8<size) by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.
Theorem region_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);destruct (proj1 Above);nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above j J)))64);lia)
M T V Head B Pos Lay Run) as Copy.
destruct(unused_leaf_old_records s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
split;[rewrite(leaf_preserves_disjoint_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qz664.

Module Qz665.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Import Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Qz549 Qz592 Qz585 Qz581 Qz588 Qz53c Qz536 Qz54a Qz596 Qz56c Qz582 Qz577 Qz572.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552.

Import Parameters.

Import Qz5a2.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz573 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3.
Import Qz5a4 Qz5a6.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz58a Qz17f Qz18c Qz590.

Import Qz5a7.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz591 Qz524 Qz14b Qz166.

Import Qz5ae.
Import Qz5ad.
Import Qz663 Qz664.
Theorem region_internal_routed_spare {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl Head Ix Ns Call);cbn [List.In];intuition congruence. }
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(unused_internal_bytes entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_region_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(region_byte_addresses tab keys nodes order cap stride key size Ranges Above (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.

Theorem region_pair_routed_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(region_internal_routed_spare pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.

Theorem region_search_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
{ apply(region_pair_routed_spare u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(fresh_pair_layout u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail) as Allocator.
exists p;split.
- change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.

Theorem region_comparison_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(region_search_spare pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as (p & Layout & Post).
set(ni:=(next+n2w 1)%w) in *;set(count:=(pos+n2w 1)%w) in *.
split;[change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists (splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split.
+ change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.

Theorem region_public_spare {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
disjoint_table_query tab keys nodes order cap stride key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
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
change(ready_set_result last tab keys nodes order size stride cap pos next).
apply(region_comparison_spare st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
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
Qed.
End Qz665.

Module Qz666.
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
Import Qz63b Qz530 Qz5b0 Qz5b1.
Import Qz505 Qz5a5 Qz5a4 Qz531 Qz52d Qz594 Qz502 Qz5b3 Qz54c.
Theorem growing_internal_fresh {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists ns ord,fresh_layout t tab heap ns ord pos size stride (2*cap)(idx+n2w 1)%w.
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
destruct(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(Id & Dom & Hdr).
split;[exact Id|exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride (2*cap)(idx+n2w 1)%w)].
apply(transport_fresh_layout pre fin);[|exact(conj Lz Header)].
intros off w SmallOff _ [D W];split;[rewrite Dom;exact D|exact(eq_trans(Hdr off SmallOff)W)].
Qed.
Theorem internal_resize_layout {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->exists ns ord,fresh_layout t tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w.
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_internal_fresh entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=2*cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|lia].
- exists nl;split;[apply bind_other;[discriminate|exact L]|lia].
- exists n;split;[apply bind_other;[discriminate|exact N]|lia].
- exists p;split;[apply bind_other;[discriminate|exact P]|lia]. }
exists ns,ord;change(fresh_layout fin tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w).
apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab ns ord (2*cap) w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End Qz666.

Module Qz667.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz639 Qz562 Qz505.
Import Qz65c Qz521 Qz569.
Import Qz5b9 Qz638 Qz63b Qz50f Qz86 Qz16a.
Lemma grow_call_frontier {F}(s t:state 64 F) tab heap cap stride:
code s=guest_table ->has_word s(strlit "t")tab ->growth_header s tab heap cap stride ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
growth_fits cap stride ->allocated_growth_fits cap stride ->evaluate(grow_call,s)=(None,t) ->
gas_cell t tab 32=Word heap /\exists ord stop,gas_cell t tab 48=Word ord /\heap_ptr_at t stop /\w2n ord+(2*cap+1)*8<=w2n stop /\aligned 3 stop.
Proof.
intros Code T (Hp & Dc & Cap & Ds & St) Low Lim Fit Large E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & ret & mid & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(grow_relocation_frontier en mid tab heap cap stride ret Code eq_refl Hp Low Lim Dc Cap Ds St Fit Large Body)
as(((ns & oo & R & Below & Room & K & N & O) & _) & ord & stop & Order & Stop & Bound & Limit & Align).
split;[exact K|exists ord,stop;exact(conj Order(conj Stop(conj Bound Align)))].
Qed.
Theorem growing_node_storage {F} (s t:state 64 F) tab heap old order idx cap stride ret:
code s=guest_table ->array_ranges tab old order cap ->gas_cell s tab 40=Word old ->gas_cell s tab 48=Word order ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 heap ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros Code R Old OldOrd T Head Hp Lim Ah Al AO Size Grow Fit Large Run.
pose proof R as (Lo & NR & OR);assert(Low:w2n tab+88<=w2n heap) by lia.
assert(Small:cap<dimword 64) by(pose proof(w2n_lt idx);lia).

destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qzf0.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Guard));exact T2).
pose proof(grow_call_header two u tab heap cap stride 64 ltac:(auto) Code T2 H Low Lim Fit Large Guard) as K.
change(gas_cell u tab 64=gas_cell two tab 64) in K.
assert(Slot:leaf_table_slot u tab 64 idx) by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Guard));exact Dn|rewrite K;exact Nv]).
destruct(grow_call_heap two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as (((nodes & ord & R2 & _ & _ & _ & NP & OP) & _) & _).
destruct(grow_call_frontier two u tab heap cap stride Code T2 H Low Lim Fit Large Guard) as(Key & oo & stop & Order & Stop & Bound & As).
destruct(grow_call_node_cells two u tab heap old cap stride Code T2 H Low Lim Old Al Lo ltac:(lia) Fit Large Guard) as(nn & Ptr & AN & Above & Copy).
destruct(grow_call_order_cells two u tab heap order cap stride Code T2 H Low Lim OldOrd AO ltac:(lia) ltac:(lia) Fit Large Guard) as(oo' & PtrO & AO' & _).
rewrite NP in Ptr;injection Ptr as <-;rewrite OP in Order,PtrO;injection Order as <-;injection PtrO as <-.
assert(Gl:globals finish=globals u) by(exact(globals_check_sound _ copy_globals_env node_finish eq_refl u finish _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard) Code) End)).
pose proof(finish_node_footprint u finish tab idx ret Tu Slot End) as Keep.
assert(Hdr:forall f,f<64 ->gas_cell finish tab f=gas_cell u tab f).
{ intros f B;unfold gas_cell;apply Keep;intro E;apply offset_equal in E;[lia|change(f<18446744073709551616);lia|reflexivity]. }
change(table_array_storage finish tab (2*cap));exists heap,nodes,ord,stop.
rewrite !Hdr by lia;split;[exact Key|split;[exact NP|split;[exact OP|]]].
split;[exact Ah|split;[exact AN|split;[exact AO'|split;[unfold heap_ptr_at;rewrite Gl;exact Stop|]]]].
exact(conj As Bound).
Qed.
End Qz667.

Module Qz668.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz9d.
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
Import Qz63b Qz530 Qz5b0 Qz5b1.
Import Qz505 Qz5a5 Qz5a4 Qz531 Qz52d Qz594 Qz502 Qz5b3 Qz54c.
Import Qz5b9 Qz667 Qz16a Qz86.
Import alignment.
Import Qz666.
Definition array_storage_bounds {F}(s:state 64 F) (keys nodes order:word 64) cap:=aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\
exists hp,heap_ptr_at s hp /\aligned 3 hp /\w2n order+(cap+1)*8<=w2n hp.
Lemma storage_bounds {F}(s:state 64 F) tab keys nodes order pos size stride cap:
insertion_table_layout s tab keys nodes order pos size stride cap ->table_array_storage s tab cap ->array_storage_bounds s keys nodes order cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(k & n & o & hp & K0 & N0 & O0 & Ak & An & Ao & Hp & Ah & End).
rewrite K in K0;injection K0 as <-;rewrite N in N0;injection N0 as <-;rewrite O in O0;injection O0 as <-.
exact(conj Ak(conj An(conj Ao(ex_intro _ hp(conj Hp(conj Ah End)))))).
Qed.
Lemma bounds_storage {F}(s:state 64 F) tab keys nodes order pos size stride cap:
insertion_table_layout s tab keys nodes order pos size stride cap ->array_storage_bounds s keys nodes order cap ->table_array_storage s tab cap.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & (_ & K) & (_ & N) & _ & (_ & O))
(Ak & An & Ao & hp & Hp & Ah & End).
exists keys,nodes,order,hp;auto 9.
Qed.
Lemma storage_same_fields {F}(s t:state 64 F) tab cap:
globals t=globals s ->(forall off,off=32 \/off=40 \/off=48 ->gas_cell t tab off=gas_cell s tab off) ->
table_array_storage s tab cap ->table_array_storage t tab cap.
Proof.
intros G H (k & n & o & hp & K & N & O & Ak & An & Ao & Hp & Ah & End).
exists k,n,o,hp;rewrite !H by auto;unfold heap_ptr_at in *;rewrite G;auto 10.
Qed.
Theorem growing_internal_storage {F}(s t:state 64 F) tab heap keys nodes order pos size stride cap idx bit ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
2<=cap ->cap<w2n idx<=cap+1 ->insertion_table_layout s tab keys nodes order pos size stride cap ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Ah An Ao Bound Run.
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
destruct(internal_after_alloc_header pre fin tab ns ord (2*cap) idx bit ret Range ltac:(lia)
(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns)) (bind_same _ _ _) Bp Tail) as(Id & Dom & Hdr).
pose proof(growing_node_storage entry z tab heap nodes order idx cap stride _ (proj1 M) Ranges (proj2 N)(proj2 O) eq_refl Head Hp Lim Ah An Ao Bound (proj1 Grow) Fit Large Node) as At.
change(table_array_storage fin tab (2*cap));refine(storage_same_fields pre fin tab (2*cap) _ _ At).
- exact(globals_check_sound _ copy_globals_env internal_after_alloc eq_refl pre fin _ Cp Tail).
- intros off Cases;apply Hdr;lia.
Qed.
Theorem internal_resize_storage {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->table_array_storage t tab (2*cap).
Proof.
intros (Layout & Head) Hp Low Lim Min BI BL BN BP M T Bit L N P Ah An Ao Bound Run;pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(growing_internal_storage entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Ah An Ao Bound Call) as Arrays.
destruct(growing_internal_fresh entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call) as(-> & ns & ord & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord ns)) by(exact(header_read_at pre tab 40 ns Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=2*cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|lia].
- exists nl;split;[apply bind_other;[discriminate|exact L]|lia].
- exists n;split;[apply bind_other;[discriminate|exact N]|lia].
- exists p;split;[apply bind_other;[discriminate|exact P]|lia]. }
assert(Final:fresh_layout fin tab heap ns ord pos size stride (2*cap)(ni+n2w 1)%w).
{ apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab ns ord (2*cap) w off ret Small Keep Range Tp Read Slot Binds Tail). }
destruct(storage_bounds pre tab heap ns ord pos size stride (2*cap) (proj1 New) Arrays) as(Ak & Am & Ao' & stop & Hstop & As' & Space).
change(table_array_storage fin tab (2*cap));apply(bounds_storage fin tab heap ns ord pos size stride _ (proj1 Final));split;[exact Ak|split;[exact Am|split;[exact Ao'|]]].
exists stop;split;[unfold heap_ptr_at;rewrite(globals_check_sound _ copy_globals_env insertion_relink eq_refl pre fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) Code) Tail);exact Hstop|auto].
Qed.
End Qz668.

Module Qz669.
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
Import Qz54b Qz5a1.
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
Import Qz16b Qz16c.
Import Qz666 Qz5ae Qz5a4.
Import Qz5b9 Qz668.
Theorem internal_growth_pair_storage {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
aligned 3 heap ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (2*cap).
Proof.
intros (Lay & Head) Hp Low Lim Min Room Pos BN BP M T Bit V N P Ah An Ao Bound Run.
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
assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_storage pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Ah An Ao Bound Tail).
Qed.
End Qz669.

Module Qz66a.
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
Import Qz54b Qz5a1.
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
Import Qz16b Qz16c.
Import Qz666 Qz5ae Qz5a4.
Theorem internal_growth_pair_layout {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,fresh_layout t tab heap ns ord (pos+n2w 1)%w size stride (2*cap)((next+n2w 1)+n2w 1)%w.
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
assert(Heap:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Globals;exact Hp).
exact(internal_resize_layout pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) Heap Low Lim Min ltac:(lia) ltac:(lia) BN BP (mapped_preserved _ _ _ _ Call M)
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail).
Qed.
End Qz66a.

Module Qz66b.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Theorem growing_internal_ready {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_staged_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
destruct(initialized_split_after_alloc pre fin tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as (Ret & Done).
split;[exact Ret|exists nodes,ord;exact Done].
Qed.
End Qz66b.

Module Qz66c.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz65f Qz660 Qz661 Qz63b Qz592 Qz585 Qz581 Qz549 Qz536 Qz53c.
Import Qz662.
Theorem allocated_staged_key_facts {F}(s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->
sourceBase<=w2n keys ->allocated_query tab heap key size ->live n ->w2n d<w2n bits ->
staged_key_facts s old bits live tag (fun i=>slot_address keys i stride) n witness d nl key side ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists ns ord,insertion_table_layout t tab heap ns ord count size stride (2*cap) /\
staged_leaf_index t tab ns ord root(n2w size)pos nl (2*cap) live tag /\
insertion_parent live tag(recorded_edge t ns)root d p n /\
staged_key_facts t ns bits live tag (fun i=>slot_address heap i stride) n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(growing_staged_allocator s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run) as(_ & ns & ord & Lay2 & Stage2 & Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R & KeyLow & KeyEnd & _ & Width & _ & _ & Ks & Ns & _ & Os).
pose proof R as(HLow & NR & OR);pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Stage2 as(_ & (Tree2 & _) & _).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 Ns)(proj2 Os) T Head Hp Lim An Ao End (proj1 Grow) Fit Large Run) as(moved & ord2 & Ptr & _ & _ & _ & _ & _ & _ & Copy & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Ptr2) & _);rewrite Ptr2 in Ptr;injection Ptr as <-.
assert(Keys:=growing_node_key_bit s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia) Lim Ak Ah (proj2 Ks) (proj1 Grow) Fit Large Run).
assert(SmallBits:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t old ns bits live tag (fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride) n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold node_word;destruct b;f_equal;[pose proof(Copy i 2 (Bounds i V) ltac:(lia)) as E|pose proof(Copy i 1 (Bounds i V) ltac:(lia)) as E];cbn in E;rewrite E;reflexivity.
- intros i q [V| ->] B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(allocating_node_preserves_query s t tab heap cap stride idx ret key size d (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End Qz66c.

Module Qz66d.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz4a Qz561 Qz51e.
Import Qz8f Qz562 Qz156 Qzf2.
Import Qz157 Qz169 Qz167 Qz80 Qz12f.
Import Qz159 Qz154 Qz4f Qz152 Qz68 Qz1c Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz304.
Import Qz563 Qz564.
Import Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz527.
Import Qz56a Qz56b Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz502 Qz596 Qz65f Qz530.
Import Qz592 Qz581.

Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz183 Qz54d Qz66b Qz55f Qz554 Qz556.
Import Qz582 Qz5a1 Qz585.
Import Qz662 Qz663 Qz66c Qz664.
Lemma relocated_query_regions tab heap nodes ord cap stride key size:
allocated_query tab heap key size ->w2n key+size<=w2n heap ->w2n heap<=w2n nodes ->w2n nodes<=w2n ord ->
disjoint_table_query tab heap nodes ord cap stride key size.
Proof.
intros Q End NS OS;split;[now left|intros a J]. destruct(Q a J) as(B & H).
split;[exact H|split;[left;exact B|split;left;lia]].
Qed.
Theorem region_internal_keys {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->allocated_query tab heap key size ->w2n key+size<=w2n heap ->live n ->
w2n d<w2n(n2w size*n2w 8:word 64)%w ->staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\w2n heap+(2*cap+1)*stride<=w2n nodes /\staged_key_facts t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_staged_key_facts entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call) as(nodes & ord & Layout2 & Stage2 & Parent & Moved).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp ltac:(pose proof(proj1 Layout) as(G0 & G1 & G2);lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Call) as(-> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
pose proof Layout2 as(_ & _ & Room & _ & Width & _).
destruct(initialize_region_split pre fin tab heap nodes ord size stride (2*cap) root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia) Sub Small Moved Room Width (query_before_arrays _ _ _ _ _ _ _ _ _ _ Layout2 Foot Space) ltac:(pose proof(w2n_lt heap);lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as(Ret & Done & Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.

Theorem region_internal_routed {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->allocated_query tab heap key size ->w2n key+size<=w2n heap ->
has_word s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->
staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,routed_index t tab nodes ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Space Key Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(region_internal_keys entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Space Sub Small Facts Call) as(-> & ns & ord & Ready & AllKeys & (Located & Leaf & Part & Prefix & Opp) & Query & NewBit & Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Ready as((Range & BoundI & CPos & Low & KeyRoom & Size & _) & _).
exists ns,ord;change(routed_index fin tab ns ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(publish_region_split pre fin tab heap ns ord root size stride pos idx nl n p d (2*cap) live tag key witness side ret Ready NZ ltac:(lia) ltac:(lia) Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_ & _ & _ & _ & Width & _);exact Width.
- eapply relocated_query_regions;[exact Foot|exact Space|lia|destruct Range as(_ & NR & _);lia].
- pose proof(w2n_lt heap);lia.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact Key].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qz66d.

Module Qz66e.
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
Import Qz54b Qz5a1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz527 Qz528.
Import Qz52c Qz531.
Import Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.
Import Qz5a2 Qz592 Qz581 Qz549 Qz54a Qz582.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz666 Qz5ae Qz5a4.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz573 Qz572 Qz56f Qz182 Qz54 Qz32 Qz53d Qz18a Qz2d.
Import Qz5a3 Qz577.
Import Qz5a6.
Import Qz669 Qz5b9 Qz66a.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz58a Qz17f Qz18c Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz53c.



Import Qz64b.
Import Qz5ad.
Import Qz662 Qz663 Qz664 Qz66d.
Definition resident_table_query tab heap keys nodes ord cap stride key size :=
allocated_query tab heap key size /\ w2n key+size<=w2n heap /\disjoint_table_query tab keys nodes ord cap stride key size.
Theorem resident_pair_routed {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,routed_index t tab ns ord(splice_root p ni root)size count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier (proj2(proj2 Sep)) ltac:(pose proof(w2n_lt heap);pose proof(proj1(proj2 Sep));lia) M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
exact(region_internal_routed pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret
(mapped_preserved _ _ _ _ Call M) ltac:(destruct Ranges as(_ & NR & _);lia) Layout Stage Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim An Ao End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict (proj1 Fits)(proj2 Fits) Str Ak Ah KB (proj1 Sep) (proj1(proj2 Sep))
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))) KF Tail).
Qed.

Theorem resident_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,ready_routed_table t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
destruct(resident_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact Routed|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Theorem resident_search_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,ready_routed_table t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,ready_routed_table fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(resident_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(ready_routed_table(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Theorem resident_comparison_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_set_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(resident_search_growth pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(ready_routed_table(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem resident_public_growth {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_set_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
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
change(growing_set_result last tab heap keys nodes order size stride cap pos next).
apply(resident_comparison_growth st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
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
Qed.
End Qz66e.

Module Qz66f.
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
Import Qz64d Qz665 Qz66e.
Definition live_heap_table {F} (s:state 64 F) (heap tab:word 64) size stride :=
exists keys nodes order half pos next, let cap:=2*half in
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Definition owned_heap_table {F} (s:state 64 F) (heap tab:word 64) size stride (P:word 64 ->word 64 ->word 64 ->N ->Prop) :=
exists keys nodes order half pos next, let cap:=2*half in
P keys nodes order cap /\
ready_routed_table s tab keys nodes order size stride cap pos next /\
0<w2n next<=cap /\w2n next=2*w2n pos /\1<=half /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\w2n order+(cap+1)*8<=w2n heap.

Theorem insert_owned_heap_table {F} (s t:state 64 F) tab heap key value ret size stride lanes P:
owned_heap_table s heap tab size stride P ->
(forall oldk oldn oldo cap ns ord, P oldk oldn oldo cap ->w2n heap<=w2n ns ->w2n heap<=w2n ord ->P heap ns ord (2*cap)) ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,ready_routed_table s tab keys nodes ord size stride cap pos next -> P keys nodes ord cap ->
resident_table_query tab heap keys nodes ord cap stride key size) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride P.
Proof.
intros (keys & nodes & order & half & pos & next & Protected & Ready & Bounds & Twice & Min & Ak & An & Ao & End)
Growth Hp Ah Limit Base Width Lanes Query M T K V Run.
set(cap:=2*half) in *.
pose proof Ready as((((TL & NR & ORoom) & KL & _ ) & _) & _).
change(w2n heap_limit) with 2952790016 in ORoom.
pose proof(Query keys nodes order cap pos next Ready Protected) as Regions.
assert(Front:allocated_through(w2n heap)(globals s)) by(exists heap;split;[exact Hp|lia]).
destruct(setter_keeps_frontier (w2n heap) s t _ M Front Run Logic.I) as(stop & Ptr & Grows & Fits).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ heap (conj Hp Ah)) Run Logic.I) as(h & Other & Al).
rewrite Ptr in Other;injection Other as <-. exists stop;split;[exact Ptr|split;[exact Al|split;[lia|]]].
assert(Next:w2n((next+n2w 1)+n2w 1)%w=w2n next+2).
{ rewrite !frame_slot_offset by(change(dimword 64) with 18446744073709551616;
try rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia);lia. }
assert(Count:w2n(pos+n2w 1)%w=w2n pos+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(Hit:ready_routed_table t tab keys nodes order size stride cap pos next ->owned_heap_table t stop tab size stride P).
{ intro R;exists keys,nodes,order,half,pos,next;split;[exact Protected|split];[exact R|].
repeat split;try assumption;unfold cap in *;lia. }
destruct(N.eq_dec(w2n next)cap) as [Edge|Spare].
- destruct(resident_public_growth s t tab heap keys nodes order pos size stride lanes cap next value key ret Ready
ltac:(lia) Edge ltac:(lia) Hp Limit ltac:(lia) Ak An Ao Ah End Lanes ltac:(unfold cap;lia) Regions M T V K Width Run)
as[Same|(ns & ord & New & Storage)];[exact(Hit Same)|].
destruct(grown_storage_alignment _ _ _ _ _ _ _ _ _ _ New Storage) as(hp & HP & AK & AN & AO & Room).
unfold heap_ptr_at in HP;rewrite Ptr in HP;injection HP as <-.
exists heap,ns,ord,cap,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
+ pose proof New as((((NT & NN & NO) & NK & KN & _) & _) & _).
assert(HN:w2n heap<=w2n ns) by(exact(N.le_trans _ _ _ (N.le_add_r _ _) KN)).
eapply Growth;[exact Protected|exact HN|exact(N.le_trans _ _ _ HN (N.le_trans _ _ _ (N.le_add_r _ _) NN))].
+ split;[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
- destruct(region_public_spare s t tab keys nodes order pos size stride cap next value key ret Ready
ltac:(lia) ltac:(lia) ltac:(lia) (proj2(proj2 Regions)) ltac:(pose proof(proj1(proj2 Regions));pose proof(w2n_lt heap);lia) M T V K Width Run)
as[Same|New];[exact(Hit Same)|].
exists keys,nodes,order,half,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split;[exact Protected|split];[exact New|].
repeat split;try assumption;rewrite ?Next,?Count;unfold cap in *;lia.
Qed.

Theorem insert_live_heap_table {F} (s t:state 64 F) tab heap key value ret size stride lanes:
live_heap_table s heap tab size stride ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
(forall keys nodes ord cap pos next,ready_routed_table s tab keys nodes ord size stride cap pos next ->
resident_table_query tab heap keys nodes ord cap stride key size) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\aligned 3 stop /\ w2n heap<=w2n stop<=w2n heap_limit /\
live_heap_table t stop tab size stride.
Proof.
intros (keys & nodes & ord & half & pos & next & Layout) Hp Ah Lim Base Width Str Query M T K V Run.
eassert(Entry:owned_heap_table s heap tab size stride (fun _ _ _ _=>True)).
{ exists keys,nodes,ord,half,pos,next;auto. }
destruct(insert_owned_heap_table s t tab heap key value ret size stride lanes _ Entry
ltac:(intros;exact Logic.I) Hp Ah Lim Base Width Str (fun k n o c p nx R _=>Query k n o c p nx R) M T K V Run)
as(stop & Ptr & Al & Grows & ks & ns & os & h & p & n & _ & Post).
exists stop;split;[exact Ptr|split;[exact Al|split;[exact Grows|]]].
exists ks,ns,os,h,p,n;exact Post.
Qed.
End Qz66f.

Module Qz670.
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
Import Qz65b.
Import Qz63e.
Definition segment_apart (base:word 64) bytes (other:word 64) len :=
w2n base+bytes<=w2n other \/w2n other+len<=w2n base.
Definition contained_word (base:word 64) bytes (a:word 64) :=
w2n base<=w2n a /\w2n a+8<=w2n base+bytes.
Lemma segment_packet base bytes a heap:
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(heap:word 64) ->contained_word base bytes a ->
exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\
cells(saved_arena_packet out(n2w 0)(n2w 0))a.
Proof.
intros Low Size Room (Start & End);pose proof(w2n_lt heap) as Top;pose proof(w2n_lt a) as Fit.
destruct(N.le_gt_cases(w2n a+16)(w2n base+bytes)) as[First|Last].
- exists(n2w(w2n a-80));assert(Off:w2n(n2w(w2n a-80):word 64)=w2n a-80)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|left;apply w2n_11;rewrite frame_slot_offset,Off;lia]].
- exists(n2w(w2n a-88));assert(Off:w2n(n2w(w2n a-88):word 64)=w2n a-88)
by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite Off;lia|split;[rewrite Off;lia|right;apply w2n_11;rewrite frame_slot_offset,Off;lia]].
Qed.
Definition table_outside_segment base bytes tab keys nodes ord cap stride:=
segment_apart base bytes tab 88 /\segment_apart base bytes keys((cap+1)*stride) /\
segment_apart base bytes nodes((cap+1)*32) /\segment_apart base bytes ord((cap+1)*8).
Lemma setter_segment_frame {F}(s t:state 64 F) tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
((root_known_empty s tab /\node_header s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
insertion_table_layout s tab keys nodes ord pos size stride cap) \/
(table_key_width size /\ready_routed_table s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n heap ->table_outside_segment base bytes tab keys nodes ord cap stride ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,contained_word base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Size Fits (HT & KS & NS & OS) Run a Own.
destruct(segment_packet _ _ _ _ Base Size Fits Own) as(out & Low & End & Cell).
refine(separated_setter_keeps_cell s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia) Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold outside_array;
rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);unfold segment_apart in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.
End Qz670.

Module Qz671.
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
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.
Import Qz561.
Import Qzf2.
Import Qz1 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz16c.
Import Qz188.
Import Qz53e Qz51e Qz562 Qz304.
Import Qz14e Qz563 Qz564.
Import Qzd1 Qz565.
Import Qz51f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz562 Qz564 Qz561 Qzf2 Qz156.
Import Parameters SourceSemantics.
Import Qz2f5 Qz566 Qz567 Qz188 Qz159 Qz527 Qz18 Qz4a.
Import Qz56a Qz56b Qz16c Qz153 Qz184.
Import Qz16d.
Import Qz16b Qz155 Qz53f Qz17e.
Import Qz189.
Import Qz65d Qz65e Qz56c Qz558 Qz559.
Import Qz65f Qz660 Qz661 Qz592 Qz585 Qz581 Qz549 Qz536 Qz53c.
Import Qz378 Qz63b Qz63a Qz63e.
Import Qz521 Qz662 Qz634 Qz54b Qz54a.
Import Qz663 Qz66f Qz66e.
Definition table_regions tab keys nodes ord cap stride:footprint :=
fun a=>~outside_array a tab 88 \/ ~outside_array a keys((cap+1)*stride) \/
~outside_array a nodes((cap+1)*32) \/ ~outside_array a ord((cap+1)*8).
Lemma disjoint_query_intervals keys bytes key size:
w2n key+size<=dimword 64 ->(forall a,query_words key size a ->outside_array a keys bytes) ->
w2n key+size<=w2n keys \/ w2n keys+bytes<=w2n key \/bytes=0 \/size=0.
Proof.
intros Fit Apart;destruct(N.le_gt_cases(w2n key+size)(w2n keys)) as[L|L];[now left|right].
destruct(N.le_gt_cases(w2n keys+bytes)(w2n key)) as[R|R];[now left|right].
destruct(N.eq_dec bytes 0) as[->|B];[now left|];destruct(N.eq_dec size 0) as[->|S];[now right|exfalso].
set(b:=N.max(w2n keys)(w2n key));set(j:=b-w2n key).
assert(J:j<size /\w2n key+j=b /\w2n keys<=b<w2n keys+bytes) by(unfold j,b;lia).
specialize(Apart _ (ex_intro _ j(conj (proj1 J) eq_refl)));unfold outside_array in Apart.
rewrite(query_cell_address key size j Fit (proj1 J)) in Apart;lia.
Qed.
Lemma resident_from_separation tab heap keys nodes ord cap stride key size:
0<size ->size<=stride ->w2n key+size<=dimword 64 ->
(forall a,query_words key size a ->w2n a+8<=w2n heap) ->
disjoint_cells(query_words key size)(table_regions tab keys nodes ord cap stride) ->
resident_table_query tab heap keys nodes ord cap stride key size.
Proof.
intros Width S Fit Below Apart.
assert(Ranges:forall a,query_words key size a ->outside_array a tab 88 /\
outside_array a keys((cap+1)*stride) /\outside_array a nodes((cap+1)*32) /\outside_array a ord((cap+1)*8)).
{ intros a Own;specialize(Apart a Own);unfold table_regions in Apart.
repeat split;apply NNPP;intro Bad;apply Apart;tauto. }
assert(J:size-1<size) by lia.
pose proof(Below _ (ex_intro _ (size-1)(conj J eq_refl))) as End.
rewrite(query_cell_address key size (size-1) Fit J) in End.
split;[intros a Own;split;[exact(Below a Own)|exact(proj1(Ranges a Own))]|split;[lia|split;[|exact Ranges]]].
destruct(disjoint_query_intervals keys ((cap+1)*stride) key size Fit
(fun a H=>proj1(proj2(Ranges a H)))) as[L|[R|[Z|Z]]];try tauto;nia.
Qed.
End Qz671.

Module Qz672.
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
Import Qz65b.
Import Qz63e.
Import Qz66f Qz670 Qz671 Qz66e Qz662.
Definition separated_segments (owns:word 64 -> N -> Prop) tab stride keys nodes ord cap :=
forall base bytes,owns base bytes ->table_outside_segment base bytes tab keys nodes ord cap stride.

Lemma contained_outside base bytes a other len:
contained_word base bytes a -> segment_apart base bytes other len ->outside_array a other len.
Proof. unfold contained_word,segment_apart,outside_array;intros [? ?] [?|?];[left|right];lia. Qed.

Theorem insert_around_segments {F} (s t:state 64 F) tab heap key value ret size stride lanes
(owns:word 64 ->N ->Prop):
owned_heap_table s heap tab size stride (separated_segments owns tab stride) ->
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) ->
(forall a,query_words key size a ->exists base bytes,owns base bytes /\contained_word base bytes a) ->
w2n key+size<=dimword 64 ->heap_ptr_at s heap ->aligned 3 heap ->w2n heap<=w2n heap_limit ->
sourceBase<=w2n tab ->table_key_width size ->stride=8*lanes ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n heap<=w2n stop<=w2n heap_limit /\
owned_heap_table t stop tab size stride (separated_segments owns tab stride)) /\
forall base bytes a,owns base bytes ->contained_word base bytes a ->memory t a=memory s a.
Proof.
intros Entry Bounds Query Fit Hp Ah Limit Base Width Str M T K V Run.
split.
- eapply insert_owned_heap_table;[exact Entry| |exact Hp|exact Ah|exact Limit|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+ intros ks ns os cap ns' os' Sep Nodes Order b len Hb.
destruct(Sep b len Hb) as(Header & _);destruct(Bounds b len Hb) as(_ & _ & End).
split;[exact Header|split;[left;exact End|split;left;lia]].
+ intros ks ns os cap pos next Ready Sep.
pose proof Ready as (((_ & _ & _ & _ & Small & _) & _) & _).
apply resident_from_separation;[unfold table_key_width in Width;lia|exact Small|exact Fit| |].
* intros a H;destruct(Query a H) as(b & len & Hb & [_ End]);specialize(Bounds b len Hb);lia.
* intros a H;destruct(Query a H) as(b & len & Hb & Own).
destruct(Sep b len Hb) as(A & B & C & D);unfold table_regions.
pose proof (contained_outside _ _ _ _ _ Own A);pose proof (contained_outside _ _ _ _ _ Own B);
pose proof (contained_outside _ _ _ _ _ Own C);pose proof (contained_outside _ _ _ _ _ Own D);tauto.
- intros b len a Hb Cell;destruct Entry as(ks & ns & os & half & pos & next & Sep & Ready & Nx & Twice & Min & Ak & An & Ao & End).
destruct(Bounds b len Hb) as(Low & Size & Below).
pose proof Ready as((((Floor & NR & ORoom) & _ ) & _) & _).
eapply setter_segment_frame with(tab:=tab)(heap:=heap)(keys:=ks)(nodes:=ns)(ord:=os)(cap:=2*half)(stride:=stride)(pos:=pos)(size:=size)(next:=next)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit| |exact T|exact K|exact V| |exact Low|exact Size|exact Below|exact(Sep b len Hb)|exact Run|exact Cell].
+ lia.
+ right;split;[exact Width|split;[exact Ready|]];lia.
Qed.
End Qz672.

Module Qz673.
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
Section ProtectedUnion.
Context {F:Type} (initial start:state 64 F) (src dst:word 64)(size stride lanes:N)
(owns:word 64 ->N ->Prop).
Definition owned_query key:=w2n key+size<=dimword 64 /\
forall a,query_words key size a ->exists b len,owns b len /\contained_word b len a.
Definition source_view (s:state 64 F) := forall t:state 64 F,memaddrs t=memaddrs s ->
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) ->
classified_rows t src owned_query.


Hypothesis M:mapped initial.
Hypothesis Reach:reached Qz1e.entry_call initial union_body start.
Hypothesis Src:has_word start(strlit "src")src.
Hypothesis Dst:has_word start(strlit "dst")dst.
Hypothesis Base:sourceBase<=w2n dst.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.






End ProtectedUnion.
End Qz673.

Module Qz674.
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
Import Qz673 Qzd4 Qz153 Qz184 Qz662.
Lemma row_query_segment (keys leaf:word 64) size stride lanes cap:
aligned 3 keys ->stride=8*lanes ->size<=stride ->w2n leaf<=cap ->
w2n keys+(cap+1)*stride<dimword 64 ->
let key:=(keys+leaf*n2w stride)%w in
w2n key+size<=dimword 64 /\
forall a,query_words key size a ->contained_word keys ((cap+1)*stride) a.
Proof.
intros A Step Width Index End key.
assert(I:w2n leaf*stride+stride<=(cap+1)*stride) by nia.
assert(E:w2n key=w2n keys+w2n leaf*stride).
{ unfold key;rewrite <-(n2w_w2n leaf) at 1;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity. }
apply aligned_iff in A;change(w2n keys mod 8=0) in A.
assert(R:((cap+1)*stride) mod 8=0) by(rewrite Step;replace ((cap+1)*(8*lanes)) with (((cap+1)*lanes)*8) by ring;apply N.mod_mul;discriminate).
split;[lia|]. intros a (j & J & ->);unfold contained_word;rewrite(query_cell_address key size j) by lia.
lia.
Qed.

Theorem routed_source_view {F} (s:state 64 F) src keys nodes ord size stride lanes cap pos next
(owns:word 64 -> N ->Prop):
ready_routed_table s src keys nodes ord size stride cap pos next ->
w2n next<=cap ->aligned 3 keys ->stride=8*lanes ->
owns src 88 ->owns keys ((cap+1)*stride) ->owns ord ((cap+1)*8) ->
source_view src size owns s.
Proof.
intros ((Lay & _) & root & live & tag & (Index & _) & Live) Next Al Step Header KeyArray OrdArray.
destruct Lay as((NR & ORoom & Fit) & Tab & Nodes & Pc & Small & _ & Str & Ks & _ & Count & Order).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
change(w2n heap_limit) with 2952790016 in Fit.
intros t Dom Same.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s src off v ->leaf_table_slot t src off v).
{ intros off v B [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same src 88 _ Header);[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia. }
exists pos;split;[apply Slot;[lia|exact Count]|]. intros i In;destruct(Rows i In) as(leaf & Read & Valid).
specialize(Live leaf Valid);exists keys,(n2w stride),ord,leaf.
split;[apply Slot;[lia|exact Ks]|split;[apply Slot;[lia|exact Str]|split;[apply Slot;[lia|exact Order]|split]]].
- rewrite(Same ord ((cap+1)*8) _ OrdArray);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i) at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by
(change(dimword 64) with 18446744073709551616;lia);lia.
- destruct(row_query_segment keys leaf size stride lanes cap Al Step Small ltac:(lia)
ltac:(change(dimword 64) with 18446744073709551616;lia)) as(End & Words).
split;[exact End|intros a H;exists keys,((cap+1)*stride);auto].
Qed.
End Qz674.

Module Qz675.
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
Definition table_segment tab ks ns ord cap stride (b:word 64) len:=
(b=tab /\len=88) \/ (b=ks /\len=(cap+1)*stride) \/ (b=ns /\len=(cap+1)*32) \/(b=ord /\len=(cap+1)*8).
Theorem frame_routed_table {F}(s t:state 64 F) tab ks ns ord size stride lanes cap pos next:
ready_routed_table s tab ks ns ord size stride cap pos next ->w2n next<=cap ->
aligned 3 ks ->stride=8*lanes ->table_key_width size ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,table_segment tab ks ns ord cap stride b len ->contained_word b len a ->memory t a=memory s a) ->
ready_routed_table t tab ks ns ord size stride cap pos next.
Proof.
intros((Layout & Head) & root & live & tag & (Idx & Part & Prefix) & Bound) Nx Al Step Width Dom Endian Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Live O;pose proof(Bound i Live) as Valid;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
split.
- split.
+ pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
- exists root,live,tag;split;[|exact Bound].
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qz581.slot_address ks i stride)(fun i=>Qz581.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qz581.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qz581.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto].
Qed.
End Qz675.

Module Qz676.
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
Import Qz188.
Definition empty_owned_table {F}(s:state 64 F) (heap tab:word 64) size stride (owns:word 64 ->N ->Prop):=
exists ks ns ord half,let cap:=2*half in
insertion_table_layout s tab ks ns ord (n2w 0) size stride cap /\
node_header s tab (n2w 0)(n2w 1)cap stride /\root_known_empty s tab /\1<=half /\
aligned 3 ks /\aligned 3 ns /\aligned 3 ord /\w2n ord+(cap+1)*8<=w2n heap /\
separated_segments owns tab stride ks ns ord cap.

Theorem first_owned_table_insert {F}(s t:state 64 F) tab heap size stride owns key value ret:
empty_owned_table s heap tab size stride owns ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n heap) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t heap /\owned_heap_table t heap tab size stride (separated_segments owns tab stride) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)
Bounds Hp Limit M T K V Run.
set(cap:=2*half) in *.
destruct(empty_table_set_ready s t tab (n2w 1) size stride ks ns ord (n2w 0) cap (Word value) ret M T V
Empty Head ltac:(change(1<=cap);unfold cap;lia) ltac:(change(0<cap);unfold cap;lia) Lay Run) as(G & Ready).
split;[unfold heap_ptr_at;rewrite G;exact Hp|split].
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split;[exact Sep|split].
+ apply singleton_ready_routed;[lia|exact Ready].
+ repeat split;try assumption;change(2<=2*half);lia.
- intros b len a O Own;destruct(Bounds _ _ O) as(Low & Size & Fits).
pose proof Lay as((Floor & NR & ORoom) & _).
eapply setter_segment_frame with(tab:=tab)(heap:=heap)(pos:=n2w 0)(next:=n2w 1)(size:=size)
(keys:=ks)(nodes:=ns)(ord:=ord)(cap:=cap)(stride:=stride)(key:=key)(value:=value);
[exact M|exact Hp|lia|exact Limit|unfold cap;lia|exact T|exact K|exact V| |exact Low|exact Size|exact Fits|exact(Sep b len O)|exact Run|exact Own].
left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
Qed.
End Qz676.

Module Qz677.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import Qz4a Qz3a Qz16.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503 Qz151 Qz506.
Import Qz504 Qz505.
Lemma stored_scalar {F} (s t:state 64 F) a e addr w :
eval s a=Some (ValWord addr) -> eval s e=Some (Val w) ->
evaluate(panLang.Store a e,s)=(None,t) ->
memaddrs s addr /\ memory t addr=w /\
(forall x,x<>addr -> memory t x=memory s x).
Proof.
intros A W E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,W in E.
cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct (classical_dec (pred_set.IN addr (memaddrs s))) as [inside|];[|discriminate E].
injection E as <-. split;[exact inside|]. cbn [memory set_memory].
split;[rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence|].
intros x X;rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Lemma marked_value_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret value:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
memory s(node_field_word nodes idx(n2w 8))=value -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 8) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 8));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem leaf_copy_value {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (panLang.Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(node_field_word nodes idx(n2w 8))=value).
{ exact(proj1(proj2(stored_scalar u z _ (Var Local(strlit "value")) _ _ (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8))). }
destruct(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16) as(_ & _ & Other).
change(memory fin(node_field_word nodes idx(n2w 8))=value).
eapply(marked_value_survives endst fin tab nodes idx bytes pos order cap ret value Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem constructed_leaf_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact (leaf_copy_value u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.
End Qz677.

Module Qz678.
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
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz40 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz186 Qz14e Qz153.
Import Qz184.
Import Qz187 Qz188.
Import Qz189 Qz501 Qz502.
Import Qz7 Qz19.
Import Qz503.
Import Qz507 Qz50f Qz151.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz508.
Import Qz509 Qz513 Qz505.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz500.
Import Qz166 Qz158 Qz14b Qz54.
Import Qz514.

Import Qz677 Qz515.
Theorem in_capacity_leaf_value {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes next(n2w 8))=value.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:leaf_array_layout pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as (R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
pose proof(constructed_leaf_value pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
exact Result.
Qed.

Lemma first_insert_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
pose proof(in_capacity_leaf_value entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as Cell.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(return_after_store _ _ _ _ _ _ Tail) as(fin & Store & End).
pose proof(return_zero_state _ _ _ End) as EndState.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lp:has_word pre(strlit "nl")idx) by apply bind_same.
destruct(stored_word pre fin _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) Lp Store) as(_ & _ & Other).
change(memory u(node_field_word nodes idx(n2w 8))=value);rewrite EndState;change(memory fin(node_field_word nodes idx(n2w 8))=value).
rewrite Other;[exact Cell|].
destruct Layout as((Low & NR & OR) & _);intro Eq;apply(f_equal w2n) in Eq.
rewrite(bounded_node_field nodes idx(n2w 8)cap ltac:(pose proof(w2n_lt order);lia) Ix ltac:(reflexivity)),frame_slot_offset in Eq by(pose proof(w2n_lt order);lia).
change(w2n(n2w 8:word 64)) with 8 in Eq;lia.
Qed.

Theorem empty_table_set_value {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> memory t(node_field_word nodes idx(n2w 8))=value.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
exact(first_insert_value st0 fin tab idx size stride keys nodes order pos cap value ret
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.
End Qz678.

Module Qz679.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import Qz54.
Definition local_destination (dst:option varname):option(varkind*varname):=
match dst with Some n=>Some(Local,n)|None=>None end.
Definition restored_bindings {F}(s:state 64 F)(dst:option varname)(ret:panSem.v 64):=
match dst with Some n=>locals s |+ (n,ret)|None=>locals s end.
Lemma returning_local_call {F}(s t:state 64 F) dst f args:
evaluate(Call(Some(local_destination dst,None)) f args,s)=(None,t) ->
exists body ls sh ret u,Qz81.entry_call s f args body ls sh /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
state_frame t=state_frame u /\locals t=restored_bindings s dst ret.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ args) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[p [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|].
exists p,ls,sh,v,u;split;[exists vs;auto|split;[exact B|]].
destruct dst;cbn [local_destination] in E.
- destruct(is_valid_value _ _ _ _) in E;[injection E as <-;split;reflexivity|discriminate E].
- injection E as <-;split;reflexivity.
Qed.
End Qz679.

Module Qz67a.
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
Definition bind_inner:prog 64:=Call(Some(Some(Local,strlit "binner"),None))(strlit "htab_new")
[panLang.Const(n2w 32);panLang.Const(n2w 8)].
Definition publish_inner:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")].
Definition fresh_publication:=Seq bind_inner publish_inner.
End Qz67a.

Module Qz67b.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition inner_union_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_union_into")
[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))].
Definition select_inner:exp 64:=Cmp Equal (RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)).
Definition existing_inner:prog 64:=panLang.Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))).
Definition select_and_union:=panLang.Seq (If select_inner fresh_publication existing_inner) inner_union_call.




Local Opaque guest_table evaluate.
End Qz67b.

Module Qz67c.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Local Abbreviation get_body:=(function_body guestFn_htab_get).










Example get_decl:FLOOKUP guest_table(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],(get_body,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz67c.

Module Qz67d.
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
Fixpoint local_returns(p:prog 64):option(list(exp 64)):=
match p with
|Skip=>Some []
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match local_returns a,local_returns b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>local_returns p
|_=>None end.
Local Opaque evaluate.
Theorem reached_return_expression {F} p xs:local_returns p=Some xs ->
forall (root:prog 64)(start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs /\ reached root start (panLang.Return expr) st /\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn [local_returns] in Check;try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval st0 e) as[val|] eqn:E;[|discriminate Run];destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(p,_)) as[o u] eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Body].
- destruct(local_returns p1) as[lefts|];[|discriminate Check];destruct(local_returns p2) as[rights|];[injection Check as <-|discriminate Check].
destruct(evaluate(p1,st0)) as[[r|] u] eqn:First.
+ injection Run as -> <-. destruct(IHp1 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) First) as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ (reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First)) Run) as(x & st & In & R & E).
exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(local_returns p1) as[lefts|];[|discriminate Check];destruct(local_returns p2) as[rights|];[injection Check as <-|discriminate Check].
destruct(eval st0 e) as[[[w]| | ]|] eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G)) as Branch.
destruct(negb _) eqn:Z in Run,Branch.
+ destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;left;exact In|auto].
+ destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run) as(x & st & In & R & E);exists x,st;split;[apply in_or_app;right;exact In|auto].
- destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate Run].
destruct(clock st0=?0) eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_)) as[[r|] u] eqn:B;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as[o z] eqn:Body;injection Run as -> _.
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body].
repeat split;assumption.
- injection Check as <-;destruct(eval st0 e) eqn:E;[|discriminate Run];destruct(_<=?_) in Run;[injection Run as -> _|discriminate Run].
exists e,st0;split;[now left|auto].
Qed.
End Qz67d.

Module Qz67e.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Import Qz67c Qz67d Qz14a Qz55.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation merge_body:=(function_body guestFn_merge_tx_into_block).
Definition lookup_missing:exp 64:=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition lookup_value_address:exp 64:=Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].
Definition lookup_found:exp 64:=panLang.RStruct[panLang.Const(n2w 1);panLang.Load One lookup_value_address].
Example lookup_returns:local_returns get_body=Some[lookup_missing;lookup_missing;lookup_found].
Proof. reflexivity. Qed.
Lemma checked_lookup_return_value {F} p (s t:state 64 F) ret:
local_returns p=Some[lookup_missing;lookup_missing;lookup_found] ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached p s (panLang.Return lookup_found)st /\
eval st(panLang.Load One lookup_value_address)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof.
intros Returns Run;destruct(reached_return_expression _ _ Returns p s s t ret (reached_root _ _) Run)
as(e & st & [<-|[<-|[<-|[]]]] & At & Read);try solve[left;injection Read as <-;reflexivity].
right;change(eval st(panLang.RStruct[panLang.Const(n2w 1);panLang.Load One lookup_value_address])=Some ret) in Read.
remember(panLang.Load One lookup_value_address) as expr in Read;cbn [eval extra.OPT_MMAP] in Read.
destruct(eval st expr) as[v|] eqn:Val in Read;[|discriminate Read];subst expr.
injection Read as <-;exists st,v;auto.
Qed.
Lemma lookup_return_value {F}(s t:state 64 F) ret:
evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/
exists st val,reached get_body s (panLang.Return lookup_found)st /\
eval st(panLang.Load One lookup_value_address)=Some val /\ret=panSem.RStruct[ValWord(n2w 1);val].
Proof. exact(checked_lookup_return_value get_body s t ret lookup_returns). Qed.
End Qz67e.

Module Qz67f.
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
Import Ast.
Import Qz64f Qz318.
Import string.
Import Qz650 Qz652 Qz629.
Import Qz649 Qz31e Qz31f Qz651 Qz1.
Import Qz655 Qz3b8 Qz32b Qz1e.
Import asm.
Import Qz67a Qz656.
Import Qz67b Qz657 Qz54.
Import Qz67c Qz67d Qz14a Qz55.
Import Qz67e Qz650 Qz64f Qz651 Qz14b Qz629 Qz627.
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Definition after_find:=match get_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition eq_reader(f:mlstring):=bool_decide(f=strlit "memeq").
Definition hit_pair(p:prog 64):=match p with panLang.Return(panLang.RStruct[panLang.Const one;panLang.Load One _])=>bool_decide(one=n2w 1)|_=>false end.
Example hit_frame_checks:forallb(excluded_entry hit_pair eq_reader)(functions guestAst)=true /\
local_path_check(strlit "t")eq_reader after_find=true /\local_path_check(strlit "leaf")eq_reader after_find=true /\
checked_frame_control(fun _=>false)eq_reader after_find=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma hit_frame {F}(start st:state 64 F):code start=guest_table ->reached after_find start(panLang.Return lookup_found)st ->
FLOOKUP(locals st)(strlit "t")=FLOOKUP(locals start)(strlit "t") /\
FLOOKUP(locals st)(strlit "leaf")=FLOOKUP(locals start)(strlit "leaf") /\state_frame st=state_frame start.
Proof.
intros Code At;destruct hit_frame_checks as(Closed & T & Leaf & Frame).
split;[exact(checked_local_at_site hit_pair eq_reader _ _ _ Closed Code T _ _ At eq_refl)|split].
- exact(checked_local_at_site hit_pair eq_reader _ _ _ Closed Code Leaf _ _ At eq_refl).
- refine(checked_frame_at_site hit_pair eq_reader eq_reader after_find start
(fun s=>s=state_frame start) Closed (fun _ x=>x) Code _ _ _ Frame eq_refl At eq_refl).
intros f vs p ls rt H L entry finish v Reach Run Initial.
apply bool_decide_spec in H;subst f;lookup_merge_table_body L (function_body guestFn_memeq).
rewrite(comparison_preserves_frame entry finish _ (path_code _ _ Code _ _ Reach) Run);exact Initial.
Qed.
End Qz67f.
