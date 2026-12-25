From Candidate Require Import ProofBatch0000 ProofBatch0010 ProofBatch0059 ProofBatch0046 ProofBatch0003 ProofBatch0032 ProofBatch0034 ProofBatch0029 ProofBatch0079 ProofBatch0069 ProofBatch0068 ProofBatch0027 ProofBatch0056 ProofBatch0051 ProofBatch0039 ProofBatch0049 ProofBatch0078 ProofBatch0063 ProofBatch0024 ProofBatch0004 ProofBatch0002 ProofBatch0036 ProofBatch0021 ProofBatch0007 ProofBatch0038 ProofBatch0025 ProofBatch0058 ProofBatch0044 ProofBatch0045 ProofBatch0052 ProofBatch0030 ProofBatch0050 ProofBatch0055 ProofBatch0067 ProofBatch0012 ProofBatch0014 ProofBatch0060 ProofBatch0011 ProofBatch0064 ProofBatch0022 ProofBatch0023 ProofBatch0001 ProofBatch0053 ProofBatch0040 ProofBatch0016 ProofBatch0019 ProofBatch0020 ProofBatch0013 ProofBatch0008 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0041 ProofBatch0043 ProofBatch0075 ProofBatch0017 ProofBatch0026 ProofBatch0031 ProofBatch0028 ProofBatch0037 ProofBatch0054 ProofBatch0035 ProofBatch0009 ProofBatch0057 ProofBatch0065 ProofBatch0070 ProofBatch0042 ProofBatch0048 ProofBatch0071 ProofBatch0062 ProofBatch0066 ProofBatch0073 ProofBatch0076 ProofBatch0077.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module Qz1a80.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18 Qz1 Qz5 Qz3 Qz159 Qz1029 Qz9ac Qz63 Qz41a Qz44f Qz3ab Qz1a7f Qz1a31 Qz1514 Qz151e Qz1490 Qz148e Qz378 Qzebc Qzeed Qz1a1f Qzc08 Qz670 Qzc06 Qz67 Qzb21.
Open Scope N_scope.
Import Qz1483 Qz1485 Qz19ec Qz1268 Qz123d Qz31e Qz1010 Qz81 Qze89 Qz123e Qz4f Qz4f9 Qz2ac.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz1a80.

Module Qz1a81.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz81 Qz318 Qz4f Qz41a Qz44f Qz1e Qze3 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz44a Qz44e Qz41a Qz450 Qz0 Qz608 Qz44d.
Import Qz459 Qz5f7 Qz5d5 Qz63 Qz330 Qz3ad Qz454.
Local Definition root_mark(p:prog 64):=match p with
|Dec k _ (panLang.Load _ _) (Seq (If _ _ _) (DecCall _ _ name _ _))=>bool_decide(k=strlit "root" /\name=strlit "node_hash")
|_=>false end.
Example early_root_exclusion:forallb(excluded_entry root_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_root {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site root_mark early_calls a=true ->root_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_root_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_root_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
root_mark p=true ->reached Qz1e.entry_call s p u ->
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
destruct(skip_before_root first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_root sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_root sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Local Example root_arena_exclusions:
forallb(excluded_entry root_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry root_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_root_resources {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->reached Qz1e.entry_call start(function_body guestFn_mpt_root)s ->
guest_arenas s /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B U P R;split;[|exact(source_root_workspace start s (function_body guestFn_mpt_root) M B eq_refl R)].
destruct root_arena_exclusions as(A & I).
refine(paired_source_arena root_mark start s (function_body guestFn_mpt_root) 0 A I eq_refl eq_refl _ _ _ M B U P eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1a81.

Module Qz1a82.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18 Qz1 Qz5 Qz3 Qz159 Qz1029 Qz9ac Qz63 Qz41a Qz44f Qz3ab Qz1a7f Qz1a31 Qz1514 Qz151e Qz1490 Qz148e Qz378 Qzebc Qzeed Qz1a1f Qzc08 Qz670 Qzc06 Qz67 Qzb21.
Open Scope N_scope.
Import Qz1483 Qz1485 Qz19ec Qz1268 Qz123d Qz31e Qz1010 Qz81 Qze89 Qz123e Qz4f Qz4f9 Qz2ac.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1a80 Qz1518 Qz1519 Qz151a.
End Qz1a82.

Module Qz1a83.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18 Qz1 Qz5 Qz3 Qz159 Qz1029 Qz9ac Qz63 Qz41a Qz44f Qz3ab Qz1a7f Qz1a31 Qz1514 Qz151e Qz1490 Qz148e Qz378 Qzebc Qzeed Qz1a1f Qzc08 Qz670 Qzc06 Qz67 Qzb21.
Open Scope N_scope.
Import Qz1483 Qz1485 Qz19ec Qz1268 Qz123d Qz31e Qz1010 Qz81 Qze89 Qz123e Qz4f Qz4f9 Qz2ac.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz1a80 Qz1518 Qz1519 Qz151a.
Import Parameters.
Import Qz150a Qz1a81 Qz1a82 Qz1e Qz330 Qz5d5 Qze3.
End Qz1a83.

Module Qz1a84.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz14b2 Qz14b0 Qz14d3 Qz81 Qze1 Qz1010 Qz18 Qz1e Qze3 Qz31e Qz5 Qz3 Qz101e Qzc14 Qz64 Qz54 Qz148a Qz1c Qz1011 Qz14b1 Qz1218 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz14d5 Qz1a49 Qz1a4a Qz1a42 Qz1a46 Qz1a4d Qz1503 Qz1a4f Qzfbb Qz151a Qz1502 Qz8ad Qz330 Qz5d5 Qz44f Qz927 Qzcfc Qz3de Qz8e8 Qzbcb Qz1482.
Import Qz935.
Import Qz1a51 Qz1a53 Qz1505 Qzc08 Qz31b.
Import Qz1a54 Qz1a55 Qz1a56 Qz1517 Qz1485 Qze2f Qz159 Qz1a1f Qz1514 Qz151e Qz1490 Qz4f Qz14ac Qzebc.
Import Qze97.
Import Qz2ac.
Theorem account_digest_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect ls rt:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->reached Qz1e.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->has_word caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en account_digest_site caller ->Qz81.entry_call caller(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")](function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root(n2w 1)live kinds w ->table_cell_away hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter body.
destruct(account_digest_reached_operation en caller At)as(s & Visit & Path & Mark).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path))as Time.
destruct(account_tail_from_constructor_history start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(account_operation_from_prior_items start en s caller cache roots upper h out(n2w 1) _ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0068.Qz14d5.account_checked)Path);exact Handle).
destruct(account_digest_opens_rows en caller cache roots upper h out _ ls rt(path_mapped _ _ _ _ M En)At eq_refl Roots H Done Enter)as(hp & root & live & kinds & Arg & G & Ns & Away).
exists h,hp,out,root,live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qz1a84.

Module Qz1a85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz14b2 Qz14b0 Qz14d3 Qz81 Qze1 Qz1010 Qz18 Qz1e Qze3 Qz31e Qz5 Qz3 Qz101e Qzc14 Qz64 Qz54 Qz148a Qz1c Qz1011 Qz14b1 Qz1218 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz14d5 Qz1a49 Qz1a4a Qz1a42 Qz1a46 Qz1a4d Qz1503 Qz1a4f Qzfbb Qz151a Qz1502 Qz8ad Qz330 Qz5d5 Qz44f Qz927 Qzcfc Qz3de Qz8e8 Qzbcb Qz1482.
Import Qz935.
Import Qz1a51 Qz1a53 Qz1505 Qzc08 Qz31b.
Import Qz1a54 Qz1a55 Qz1a56 Qz1517 Qz1485 Qze2f Qz159 Qz1a1f Qz1514 Qz151e Qz1490 Qz4f Qz14ac Qzebc.
Import Qze97.
Import Qz1a75 Qz1a71 Qz14e1 Qz14df Qz1a5e Qz1a83 Qz1a84 Qz123d.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[ProofBatch0079.Qz1a71.digest;account_digest_site].
Proof. vm_compute;reflexivity. Qed.
Import Qz2ac.
Theorem replay_digest_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect p args ls rt:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->reached Qz1e.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->has_word caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en p caller ->calls_here p(strlit "mpt_root")args ->Qz81.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root sec live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root sec live kinds w ->table_cell_away hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History Storage At Here Enter body.
assert(Mark:root_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter root_call(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct(storage_digest_with_prior_pair start en caller ws cache lo hi cache roots upper protect U ltac:(lia) ltac:(lia) M B P S Sites En Floor Space Hp Lim Fit Hi Ws Layout At Storage)
as(h & hp & out & root & live & kinds & H & G & Ns & Away).
pose proof(lreach_code _ _ _ _ (proj1(path_mapped _ _ _ _ M En))At)as C.
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0079.Qz1a56.root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(has_word caller(strlit "mpt")w)in Ev;unfold has_word in Ev,H;rewrite H in Ev;injection Ev as <-.
exists h,hp,out,root,(n2w 1),live,kinds;split;[exact Arg|split;[exact G|split;[exact Ns|]]].
intros row Row Cases x In;apply(Away row (proj1(truncate_row_frame body caller hp row eq_refl Row)));[destruct Cases as[Eq|Local];[auto|right;unfold has_word in Local,Roots;rewrite Roots in Local;now injection Local]|exact In].
- destruct(account_digest_from_prior_history start en caller cache roots upper ws lo hi protect ls rt M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter)
as(h & hp & out & root & live & kinds & Arg & G & Ns & Away);exists h,hp,out,root,(n2w 1),live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qz1a85.

Module Qz1a86.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18 Qz1 Qz5 Qz3 Qz159 Qz1029 Qz9ac Qz63 Qz41a Qz44f Qz3ab Qz1a7f Qz1a31 Qz1514 Qz151e Qz1490 Qz148e Qz378 Qzebc Qzeed Qz1a1f Qzc08 Qz670 Qzc06 Qz67 Qzb21.
Open Scope N_scope.
Theorem witness_root_preserves_row {F}(s t:state 64 F)h hp out root sec live kinds row fence dst ret:
mapped s ->guest_arenas s ->witness_path_graph_at s h hp out root sec live kinds ->
has_word s(strlit "m")h ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
allocated_through(w2n fence)(globals s) ->truncate_row s fence row ->
w2n sponge_frontier<=w2n(table_address row) ->
(forall x,replay_trie_cells s h hp root sec live kinds x ->table_cell_away hp row x) ->
(forall b n a,instance_segments row b n ->contained_word b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->
evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n fence)(globals t) /\truncate_row t fence row.
Proof.
intros M Arena Graph H Out Fit Lay Alloc Row Low Apart Outside E.
destruct Graph as(Hp & _ & _ & _ & _ & _ & Blocks & Floor & (Data & _) & (Root & _) & Live & _).
assert(Pool:dv_pool s hp live kinds)by(apply dv_pool_memory;exact(conj Hp(conj Blocks(conj Floor Data)))).
pose proof Alloc as(top & Top & Bound & _);unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
set(keep:=fun a=>exists b n,instance_segments row b n /\contained_word b n a).
destruct(witness_root_separated_words s t h hp root dst live kinds (w2n fence) keep ret M Arena Pool Live H Root Out Fit Lay Alloc
ltac:(intros a(b & n & Seg & Cell);destruct(replay_segment_interval s fence row b n a(proj1 Row)Seg Cell);split;[exact(Outside b n a Seg Cell)|split;[lia|split;[lia|exact(cache_segment_outside_live s h hp root sec live kinds row b n a Blocks Apart Seg Cell)]]]) E)as(Final & Words).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
split;[exact Final|apply(truncate_row_segments s t fence row Row D Byte)].
intros b n a Seg Cell;apply Words;exists b,n;auto.
Qed.
End Qz1a86.

Module Qz1a87.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18 Qz1 Qz5 Qz3 Qz159 Qz1029 Qz9ac Qz63 Qz41a Qz44f Qz3ab Qz1a7f Qz1a31 Qz1514 Qz151e Qz1490 Qz148e Qz378 Qzebc Qzeed Qz1a1f Qzc08 Qz670 Qzc06 Qz67 Qzb21.
Open Scope N_scope.
Import Qz1a86 Qz1517 Qz1a04 Qz1518 Qz1a1b Qz1010 Qz31e Qz81 Qz2ac.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1a0e Qz1516 Qz1478 Qz151a.
Import Qz1a80 Qz19ec Qz1519 Qz1a82 Qz123d Qz1268 Qz1485 Qz1a06.
Import Qz4f.
Theorem replay_digest_resident_frame {F}(en gate caller t:state 64 F)cache roots upper external hi bound p args ls rt ret:
mapped en ->has_word en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
placed_lexical_buffer en(strlit "out")32(w2n upper) ->allocated_through(w2n upper)(globals en) ->w2n sponge_frontier<=hi ->hi<=w2n cache ->
lreach replay en after_root_table gate ->has_word gate(strlit "new_roots")roots ->lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->
Qz81.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
evaluate(function_body guestFn_mpt_root,body)=(Some(panSem.Return ret),t) ->
(forall q st,lreach after_root_table gate q st ->clock t<clock st ->replay_table_pair cache roots(old_cache_words cache)st) ->
guest_arenas body ->keccak_scratch_layout body sponge_state_address sponge_pad_address sponge_frontier ->
(exists h hp scratch root sec live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp scratch root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall x,replay_trie_cells body h hp root sec live kinds x ->table_cell_away hp row x) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound t /\replay_registry_interval en upper hi t.
Proof.
intros M External Gap Order Placed Init Low Floor Begin Roots At Here Enter body Run Prior Arena Layout (h & hp & scratch & root & sec & live & kinds & Handle & Graph & Nodes & Cells) (Alloc & a & b & A & B & X & Y & R & Q & Apart & P) (Reg & Old).
pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin At)as Full.
assert(Ms:mapped body)by exact(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Full)).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock caller-1)in Time.
destruct(replay_root_table_destination en gate caller cache roots external (old_cache_words cache)(clock t)p args (function_body guestFn_mpt_root) ls rt M External Gap Order Begin At Here Enter ltac:(lia)Prior)as(dst & _ & Out & Fit & Away).
destruct Alloc as(top & Pt & Grow & Cap);pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg;change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord hp))in Hg;rewrite Hg in Pt;injection Pt as <-.
split.
- assert(Keep:forall row,truncate_row caller bound row ->(table_address row=cache \/table_address row=roots) ->allocated_through(w2n bound)(globals t) /\truncate_row t bound row).
{ intros row Row Tag;pose proof(truncate_row_frame caller body bound row eq_refl Row)as Rb.
eapply(witness_root_preserves_row body t h hp scratch root sec live kinds row bound dst ret Ms Arena Graph Handle Out Fit Layout ltac:(exists hp;exact(conj Hg(conj Grow Cap)))Rb ltac:(destruct Tag as[->| ->];lia)).
- apply(Cells _ (cache_heap_advance body bound hp row Rb Grow));destruct Tag as[E|E];[auto|right;rewrite E;exact(root_table_local gate caller roots p Roots At)].
- exact(fun base n w=>Away bound row base n w(proj1 Row)Tag).
- exact Run. }
destruct(Keep a R(or_introl A))as(Next & First);pose proof(proj2(Keep b Q(or_intror B)))as Second.
split;[exact Next|exists a,b;repeat first[assumption|split]].
- destruct(replay_root_buffer en caller(w2n upper)p args(proj1 M)Init Placed Full Here)as(addr & ex & Field & Addr & Fresh & Extent).
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 1%nat _ ex(proj1 Ms)Enter(proj1 Qz1a80.root_lookup)eq_refl Field)as(actual & _ & Ev & Local).
rewrite Addr in Ev;injection Ev as <-;unfold has_word in Out,Local;rewrite Out in Local;injection Local as <-.
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Live & _).
assert(Pool:dv_pool body hp live kinds)by(apply dv_pool_memory;exact(conj Hg(conj Blocks(conj Fd Data)))).
pose proof Reg as(top & Hreg & Bound & _);rewrite Hg in Hreg;injection Hreg as <-.
destruct(witness_root_separated_words body t h hp root dst live kinds(w2n upper)(fun a=>hi<=w2n a /\w2n a+8<=w2n upper)ret Ms Arena Pool Live Handle Root Out ltac:(pose proof(w2n_lt heap_limit);lia)
Layout Reg ltac:(intros w(L & U);split;[left;lia|split;[lia|split;[lia|intros(n & In & Offset);specialize(Nodes n In);lia]]]) Run)as(Next & W).
split;[exact Next|intros w L U;rewrite(W w(conj L U));exact(Old w L U)].
Qed.
End Qz1a87.

Module Qz1a88.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ff Qz1a01 Qz1a05 Qz1a04 Qz1a03 Qz1011.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1a06.
Import Qz1a57 Qz1a5b Qz1a6d Qze2f Qz14e1 Qz1a5e Qz14d6 Qz14d5 Qz14b2 Qz14de Qz1a6e Qz14b0 Qz1a0e Qz330 Qz5d5 Qz44f Qz927 Qz3de Qzcfc Qz8ad Qz935.
Import Qz1a85 Qz1a87 Qz1a1b Qz1a81 Qz1268 Qz123d Qz1a56 Qzbcb Qz173.
Import Qz150a.
Theorem replay_digest_from_prior_calls {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound external p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz1e.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
has_word en(strlit "out")external ->w2n external+32<=w2n cache ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->
lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->Qz81.entry_call caller(strlit "mpt_root")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach after_root_table gate q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound last /\replay_registry_interval en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order External Gap Placed At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ First (ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>after_cache_copy ->lreach replay en q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(replay_suffix_at en copied gate st q Copy New D1 D2 Path)T). }
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=hi)by(intros out H;specialize(Hash out H);unfold key_workspace_end;lia).
assert(Items:forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists r,has_word x(strlit "sw")(table_address r) /\reusable_instance_ready x cache r /\table_bytes r=20).
{ intros x Item When;destruct(Prior account_cache_item x ltac:(discriminate) ltac:(discriminate) Item ltac:(lia))as(_ & Words).
destruct(replay_item_from_interval en x cache upper bs row storage hi _ (path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor (or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en account_constructor x ->clock caller<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior account_constructor x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
assert(Storage:forall x,lreach replay en storage_handle_binding x ->clock caller<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior storage_handle_binding x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ All))as Actual.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C;pose proof Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0079.Qz1a56.root_decl Lookup)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Actual Here Enter)as Act.
destruct(reached_root_resources start _ M B P S Act)as(Arena & Lay).
pose proof(replay_digest_from_prior_history start en caller cache roots upper ws lo hi(old_cache_words cache)p args ls rt M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>replay_cache_local copied s cache account_tail Cache(fixed_binding_tail _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate) Path))
(root_table_local gate caller roots p Roots At) (fun out H=>N.le_trans _ hi (w2n cache) (Below out H)ltac:(lia))Order (fun ptr H=>N.le_trans _ hi (w2n cache) (Nib ptr H)ltac:(lia))
Items Constructor Storage All Here Enter)as Graph.
exact(replay_digest_resident_frame en gate caller last cache roots upper external hi bound p args ls rt ret (path_mapped _ _ _ _ M En)External Gap Order Placed
ltac:(exists cache;exact(conj Hp(conj Upper Lim)))Sp ltac:(lia)(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ First Second)Roots At Here Enter Run (fun q st R T=>proj1(History q st R T))Arena Lay Graph Tables Reg).
Qed.
End Qz1a88.

Module Qz1a89.
Import Qz101e.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0d Qz14df Qz1a0e Qz1a0f.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1a10 Qz1a03.
Theorem storage_tables_on_pass_before {F}(en u:state 64 F)cache roots protect buf cut:
mapped en ->lreach replay en storage_pass_loop u ->has_word u(strlit "vbuf")buf ->w2n buf+96<=w2n heap_limit ->
bounded_replay_tables cache roots protect buf u ->
(forall p args,calls_here p(strlit "mpt_set")args ->forall st pc ls rt ret t,lreach storage_pass_loop u p st ->bounded_replay_tables cache roots protect buf st ->Qz81.entry_call st(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return ret),t) ->cut<=clock t ->bounded_replay_tables cache roots protect buf t) ->
forall q caller,lreach storage_pass_loop u q caller ->cut<=clock caller ->bounded_replay_tables cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Loop))as Mu.
set(P:=fun st:state 64 F=>cut<=clock st ->bounded_replay_tables cache roots protect buf st).
apply(monotone_returning_calls storage_pass_loop u P storage_pass_calls ProofBatch0079.Qz1a10.checked_storage_calls);[intros a b E Time Before Active;exact(bounded_tables_frame _ _ _ _ a b E(Before ltac:(lia)))| |intros _;exact Init].
intros p f args Family Here s pc ls rt ret t At Before Enter Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le;pose proof(Before ltac:(lia))as Own.
pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Ms.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(bounded_tables_frame _ _ _ _ s t);
[exact(ProofBatch0068.Qz148a.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(storage_buffer_writer f)eqn:Encoder.
{ assert(HereBuf:has_word s(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop u p s (proj1(proj2(proj2 ProofBatch0068.Qz14df.pass_checked))) At);exact Buf. }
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
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run Time).
Qed.
End Qz1a89.

Module Qz1a8a.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0d Qz1a0e Qz1a10 Qz14df Qz14e1 Qz1a11 Qz14af Qz31b Qz19eb Qz3b7 Qz101e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1a89.
Theorem storage_encoding_from_prior_setters {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en after_root_table u ->lreach after_root_table u p caller ->
storage_buffer_writer f=true ->calls_here p f args ->Qz81.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
(forall fence q args,calls_here q(strlit "mpt_set")args ->
forall st callee vars result val last,lreach after_root_table u q st ->bounded_replay_tables cache roots protect fence st ->Qz81.entry_call st(strlit "mpt_set")args callee vars result ->evaluate(callee,set_locals vars(dec_clock st))=(Some(panSem.Return val),last) ->clock caller<=clock last ->bounded_replay_tables cache roots protect fence last) ->
replay_table_pair cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin At)as Route.
assert(Mark:replay_value_encoding p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(storage_encoder_buffer_origin u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(path_code _ _ (proj1 M) _ _(lreach_reached _ _ _ _(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0068.Qz14af.alloc_decl eq_refl eq_refl)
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
{ eapply(storage_tables_on_pass_before en beg cache roots protect hp (clock caller) M(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin Visit)Buf ltac:(lia) Init);[|exact Tail|apply N.le_refl].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec Time;exact(Trie hp q as0 Call st b ls0 rt0 r z (ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Visit Path) Current In Exec Time). }
assert(Local:has_word caller(strlit "vbuf")hp)by(unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop beg p caller (proj1(proj2(proj2 ProofBatch0068.Qz14df.pass_checked))) Tail);exact Buf).
destruct(storage_buffer_writes_above en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia) Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(bounded_tables_owned _ _ _ hp).
apply(bounded_older_frame _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End Qz1a8a.

Module Qz1a8b.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a06 Qz19ff Qz1a1d Qz1a13 Qz1a17 Qz151b Qz1a04 Qz1a0b Qz1a14 Qz1512 Qze2f Qzcfc Qz3de Qz330 Qz5d5 Qz44f Qz927 Qz1483 Qz1a03 Qz55 Qz1a07.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz101e Qz1a12 Qz1a0d Qz1a0e.
Import Qz1a6f Qz1a88 Qz1a8a Qz8ad Qz1268.
Theorem replay_sources_and_tables_verified {F}(start en fin caller:state 64 F)cache upper bs row storage ws lo hi q outcome external:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->truncate_row en cache row ->table_bytes row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n upper ->
checked_live_saved_pairs start ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
has_word en(strlit "out")external ->w2n external+32<=w2n cache ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "new_roots")roots /\replay_tables_and_source en cache roots upper hi caller.
Proof.
intros M B Constants P S En Whole H Al Lim Row Size Bs Slot Fit Sw Upper Ready Width Layout Floor Early Sites Hi Older Space Low Sspace Ws External Gap Placed D1 D2 At.
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(initialized_replay_pair en caller cache row bs q Me H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & gate & roots & Copy & New & Cache & Roots & Order & Mg & Init & Tail).
destruct(replay_prefix_edges en copied gate Copy New)as(E1 & E2).
pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Copy New)as Begin.
pose proof Layout as(Sponge & _ & _ & Nibble & _).
assert(Enough:112<=hi)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
assert(Alloc:allocated_through(w2n upper)(globals en))by(exists cache;exact(conj H(conj Upper Lim))).
pose proof(scoped_optional_account_frame_on_return false start en fin upper hi 0 outcome M B Constants P S En Whole
(N.le_0_l _) Sponge Nibble Early Alloc)as Opt.
exists roots;split.
{ unfold has_word;rewrite(lreach_lkeep (strlit "new_roots")after_root_table gate q caller ltac:(vm_compute;reflexivity)Tail);exact Roots. }
refine(returning_calls_with_history after_root_table gate (replay_tables_and_source en cache roots upper hi) replay_call_family(proj1 ProofBatch0079.Qz1a04.pair_sites_checked) _ _ _ q caller Tail).
- intros a b Frame (Tables & Old);split;[exact(replay_pair_frame _ _ _ a b Frame Tables)|].
exact(replay_registry_interval_frame en a b upper hi(f_equal (@memory_globals F) Frame)Old).
- intros p f args Family Here s pc ls rt ret t Site Own Enter Run History.
destruct(bool_decide(f=strlit "htab_set"))eqn:IsSet.
{ apply bool_decide_spec in IsSet;subst f.
exact(replay_table_step_from_history start en copied gate cache roots upper bs row storage hi p args M B En H Al Lim (proj1 Row)
Bs Slot Fit Sw Upper Ready Width ltac:(lia)ltac:(lia)Floor E1 E2 Cache Roots Order Here s pc ls rt ret t Site Own Enter Run History). }
pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin Site)as All.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ All))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
assert(StepTime:clock t<clock s)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock clock set_clock]in *;lia).
assert(Setter:forall x final fence q operands callee vars result val,lreach after_root_table gate q x ->calls_here q(strlit "mpt_set")operands ->
Qz81.entry_call x(strlit "mpt_set")operands callee vars result ->evaluate(callee,set_locals vars(dec_clock x))=(Some(panSem.Return val),final) ->
clock t<=clock final ->bounded_replay_tables cache roots(old_cache_words cache)fence x ->replay_registry_interval en upper hi x ->
bounded_replay_tables cache roots(old_cache_words cache)fence final /\replay_registry_interval en upper hi final).
{ intros x final fence q0 operands callee vars result val Visit Call In Body Time Cur I.
exact(replay_setter_from_prior_calls start en copied gate x final cache roots upper bs row storage ws lo hi fence q0 operands callee vars result val M B Constants P S Sites En H Al Lim(proj1 Row) Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia) Visit Call In Body (fun v z V T=>History v z V ltac:(lia))Cur I). }
destruct Own as(Tables & Old).
destruct(bool_decide(f=strlit "mpt_set"))eqn:IsTrie.
{ apply bool_decide_spec in IsTrie;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(Setter s t hp p args pc ls rt ret Site Here Enter Run (N.le_refl _) (bound_replay_tables _ _ _ hp s Ptr Tables)Old)as(Updated & I).
exact(conj(bounded_tables_owned _ _ _ hp t Updated)I). }
destruct(bool_decide(f=strlit "mpt_root"))eqn:IsRoot.
{ apply bool_decide_spec in IsRoot;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(replay_digest_from_prior_calls start en copied gate s t cache roots upper bs row storage ws lo hi hp external p args pc ls rt ret M B Constants P S Sites En H Al Lim(proj1 Row) Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Site Here Enter Run History (bound_replay_tables _ _ _ hp s Ptr Tables) Old)as(Updated & I).
exact(conj(bounded_tables_owned _ _ _ hp t Updated)I). }
split.
+ destruct(storage_buffer_writer f)eqn:Enc.
{ apply(storage_encoding_from_prior_setters en gate s t cache roots(old_cache_words cache)p f args pc ls rt ret Me Begin Site Enc Here Enter Run (fun q x V Time=>proj1(History q x V Time))).
intros fence q0 operands Call x callee vars result val final Visit Cur In Body Bound.
assert(Time:clock t<clock x)by(pose proof(evaluate_clock _ _ _ _ Body);cbn[set_locals dec_clock clock set_clock]in *;lia).
exact(proj1(Setter x final fence q0 operands callee vars result val Visit Call In Body ltac:(lia) Cur (proj2(History q0 x Visit Time)))). }
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
exact(replay_pair_frame _ _ _ s t(ProofBatch0068.Qz148a.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)Tables). }
destruct(replay_allocators f)eqn:Allocates;[exact(replay_pair_alloc s t cache roots _ f args pc ls rt ret Ms Allocates Tables Enter Run)|].
refine(replay_other_pair_frames start en gate cache roots ws lo hi M B Constants P S En Layout ltac:(lia) Begin Order p f args _ _ Here s pc ls rt ret t Site Tables Enter Run (fun q x V Lt=>proj1(History q x V Lt))).
{ unfold replay_buffer_or_trie,storage_buffer_writer in *;cbn[List.map existsb]in *;repeat rewrite Bool.orb_false_iff in *;intuition congruence. }
unfold remaining_pair_writer;rewrite Family,Read,Allocates,IsSet;reflexivity.
+ refine(replay_interval_at_call start en fin ws lo hi upper 0 outcome p f args M B P S En Whole(N.le_0_l _) ltac:(lia) Layout Early Alloc Opt Family Here _ s pc ls rt _ t All Old Enter Run Logic.I).
intro Writer;exfalso.
unfold replay_registry_writers in Writer;apply existsb_exists in Writer as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[discriminate IsSet|discriminate IsTrie|discriminate IsRoot].
- split;[exact Init|].
destruct(replay_suffix_interval en copied gate cache hi Me H Lim E1 E2)as((top & Ptr & Grow & Cap) & Words).
split;[exists top;split;[exact Ptr|lia]|intros w Lower End;apply Words;lia].
Qed.
End Qz1a8b.

Module Qz1a8c.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a06 Qz1a01 Qz1281 Qz1a17 Qzcfc Qz3de Qz330 Qz5d5 Qz44f Qze2f Qz1483.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1a04 Qz1a0e Qz1519.
Import Qz1268.
Import Qz1403.
Import Qz1a8b Qz1a6f Qz1a88 Qz19ff Qz1a1c Qz8ad Qze89 Qz123e.
Theorem prepared_replay_history {F}(start en:state 64 F)cache upper bs storage ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
has_word en(strlit "out")upper ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->block_before_output start en upper ws lo hi bs storage ->
replay_source_tables en cache /\replay_trie_table_frames en cache /\
forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args.
Proof.
intros M B Constants P S Sites En H Al Cap External Placed Gap (_ & Low & Sp & Hi & Older & Ws & Layout & Bs & BsFit & (top & row & Hp & Slot & Row & Size) & Sw & Ready & Width & Floor).
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(path_mapped _ _ _ _ M En)as Me.
assert(All:forall q caller,q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->exists r,has_word caller(strlit "new_roots")r /\replay_tables_and_source en cache r upper hi caller).
{ intros q caller D E Path;exact(replay_sources_and_tables_verified start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P S En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia) Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path). }
split.
- exists bs,row;split;[exact Row|split;[exact Size|split;[exact Bs|split;[exact Slot|]]]].
intros p x Item At;destruct(All p x ltac:(destruct Item as[->| ->];discriminate) ltac:(destruct Item as[->| ->];discriminate)At)as(r & _ & _ & Interval).
destruct(replay_item_from_interval en x cache upper bs row storage hi p Me H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Floor Item At Interval)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
- assert(Call:forall p f args caller pc ls rt ret t fence,trie_writer f ->calls_here p f args ->lreach replay en p caller ->
Qz81.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
exists roots,has_word caller(strlit "new_roots")roots /\
(bounded_replay_tables cache roots(old_cache_words cache)fence caller -> bounded_replay_tables cache roots(old_cache_words cache)fence t) /\replay_registry_interval en upper hi t).
{ intros p f args caller pc ls rt ret t fence Name Here At Enter Run.
assert(D1:p<>replay)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
assert(D2:p<>after_cache_copy)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
destruct(initialized_replay_pair en caller cache row bs p Me H Al Cap Row Size Bs Slot D1 D2 At)as(copied & gate & roots & Copy & New & Cache & Roots & Order & _ & _ & Tail).
destruct(replay_prefix_edges en copied gate Copy New)as(E1 & E2);pose proof(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Copy New)as Begin.
assert(Every:forall q st,lreach after_root_table gate q st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st V;destruct(replay_suffix_excludes_constructors gate st q V)as(D & E).
destruct(All q st D E(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin V))as(r & Actual & Own).
pose proof(root_table_local gate st roots q Roots V)as R;unfold has_word in R,Actual;rewrite R in Actual;injection Actual as <-;exact Own. }
destruct(Every _ _ Tail)as(Pair & Reg).
assert(Keep:forall b,bounded_replay_tables cache roots(old_cache_words cache)b caller ->bounded_replay_tables cache roots(old_cache_words cache)b t /\replay_registry_interval en upper hi t).
{ intros b Tables;destruct Name as[->| ->].
- exact(replay_setter_from_prior_calls start en copied gate caller t cache roots upper bs row storage ws lo hi b p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg).
- exact(replay_digest_from_prior_calls start en copied gate caller t cache roots upper bs row storage ws lo hi b upper p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia) External Gap Placed Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg). }
exists roots;split;[exact(root_table_local gate caller roots p Roots Tail)|split;[intro Tables;exact(proj1(Keep fence Tables))|]].
pose proof Pair as(hp & a & b & Ptr & _);exact(proj2(Keep hp(bound_replay_tables _ _ _ hp caller Ptr Pair))). }
split.
+ intros gate roots p f args Begin Roots Name Here b caller pc ls rt ret t At Tables Enter Run.
destruct(Call p f args caller pc ls rt ret t b Name Here(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Begin At)Enter Run)as(r & Actual & Keep & _).
pose proof(root_table_local gate caller roots p Roots At)as R;unfold has_word in R,Actual;rewrite R in Actual;injection Actual as <-;exact(Keep Tables).
+ intros p f args Name Here caller pc ls rt status t At Reg Enter Run Flow.
assert(Quiet:evm_quiet_fn f=true)by(destruct Name as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return caller t f args pc ls rt status (lreach_code _ _ _ _(proj1 Me)At)Quiet Enter Run Flow)as(ret & ->).
destruct(Call p f args caller pc ls rt ret t upper Name Here At Enter Run)as(r & _ & _ & (hp & Pt & Grow & Limit) & Words).
split;[exists hp;split;[exact Pt|lia]|intros w L U;exact(Words w L ltac:(lia))].
Qed.
End Qz1a8c.

Module Qz1a8d.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a4c Qz148f Qz1a41 Qz1a2a Qz1a27 Qz14d4 Qz14b2 Qz1a2b Qz14d5 Qz14d6 Qz14b0 Qz101e Qzc14 Qz330 Qz5d5 Qz44f Qz927 Qz14c4 Qz14ac Qz9b1 Qz1490 Qz1514 Qz1a1f Qzebc Qz935 Qz609 Qz332 Qz454 Qz44d Qz1011.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem normal_joint_insert_block {F}(start en s t:state 64 F)cache h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start replay en ->
lreach replay en(account_encoding_block addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
key_workspace_end out<=w2n cache ->owned_cache_graph s cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)) ->
has_word s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(account_encoding_block addr buf len xs,s)=(None,t) ->owned_cache_graph t cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B En At Operand Early(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart) Handle Diff Bh Lh Run.
destruct(ProofBatch0068.Qz14d4.binding_actual _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0068.Qz14d4.binding_actual _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s (account_encoding_block addr buf len xs) M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(region:=OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
destruct(allocated_account_contents s mid z cache h hp out root sec row live kinds region buf a als art ptr xs b bls brt rv
(path_code _ _ (proj1 M) _ _ Actual) Lim Al Addr Size Row G Paths Apart ltac:(unfold key_workspace_end in Early;lia) Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & Graph & Zone & Sep & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:has_word caller(strlit "state_mpt")h /\has_word caller buf hp /\has_word caller len(n2w bytes)).
{ unfold caller,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
apply(owned_cache_graph_frame endstate);[reflexivity|].
exact(account_insert_call_joint start caller endstate cache h (heap_next hp(n2w 128))out root sec row live kinds addr buf len hp bytes
M B (reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Site)) Ah Ap An Width Value Addr Size
(truncate_row_frame z caller _ _ eq_refl Ready) Graph Zone Sep Early SetRun).
Qed.


Theorem first_account_loop_insertions {F}(start en u:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start replay en ->
lreach replay en account_cache_loop u ->key_workspace_end out<=w2n cache ->
has_word u(strlit "state_mpt")h ->
forall p,account_alloc p=true ->normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)))p.
Proof.
intros M B En Loop Early Handle p Alloc s t At Prior Run.
assert(In:List.In p(List.filter account_alloc(subs account_cache_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
let one:=eval vm_compute in (List.filter account_alloc(subs account_cache_loop))in change(List.In p one)in In.
destruct In as[<-|[]].
assert(H:has_word s(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep (strlit "state_mpt") account_cache_loop u _ s ltac:(vm_compute;reflexivity)At);exact Handle).
eapply(normal_joint_insert_block start en s t);[exact M|exact B|exact En|exact(ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Loop At)|reflexivity|exact Early|exact Prior|exact H|discriminate|discriminate|discriminate|exact Run].
Qed.
End Qz1a8d.

Module Qz1a8e.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a45 Qz1a2a Qz14d5 Qz14d6 Qz1a27 Qz1a28 Qze2f Qz1a16 Qz1a25 Qz44f Qz927 Qz330 Qz5d5 Qz14c4 Qz14ac Qz935 Qz173.
Import Qz1483 Qz1a17 Qz1a13 Qz1a15 Qzcfc Qz3de.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem account_tail_from_trie_frames {F}(start en s:state 64 F)cache ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->reached Qz1e.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
replay_source_tables en cache ->replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
lreach replay en account_tail s ->
exists h out,has_word s(strlit "state_mpt")h /\has_word s(strlit "cache")cache /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
owned_cache_graph s cache h out(n2w 1)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B Constants P S Outer Floor Space H Al Lim Fit Hi Ws Layout Source Tables Trie Visit.
destruct(account_tail_parent en s Visit)as(caller & Earlier & Edge).
pose proof(replay_registry_from_trie_frames start en ws cache lo hi M B Constants P S Outer H Al Lim Hi ltac:(lia) Layout Source Tables Trie)as Writers.
assert(A:allocated_through(w2n ws)(globals en))by(exists cache;unfold heap_ptr_at in H;split;[exact H|lia]).
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(proj1 Layout)as Room;change(w2n sponge_frontier)with 2701132496 in Room.
pose proof(replay_registry_frames_at_initialized_entry start en fin ws lo hi 0 res M B Constants P S Outer Whole(N.le_0_l _)ltac:(lia) Layout Hi A Writers)as Calls.
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
pose proof(replay_registry_at_constructor en caller ws hi account_constructor args (path_code _ _ (proj1 M) _ _ Outer)A Calls(lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl))as Reg.
destruct Source as(bs & row & Row & Size & Bs & Slot & Items).
destruct(replay_pair_from_trie_frames start en caller cache row bs ws lo hi account_constructor M B Constants P S Outer H Al Lim Row Size Bs Slot Layout ltac:(lia) Items Tables ltac:(discriminate) ltac:(discriminate)Earlier)
as(roots & Cache & Roots & Wide & Pair).
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:Qz81.entry_call caller _ _ ?pc ?ls ?rt, Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
destruct(constructor_opens_cache_graph start en caller t cache roots (old_cache_words cache) account_constructor args pc ls rt ret ws cache lo hi
M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair (lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl) Enter Run)as(h & out & -> & Hash & Own) end.
exists h,out;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split];
[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cache|split;[exact Hash|apply(owned_cache_graph_frame u);[reflexivity|exact Own]]].
Qed.
End Qz1a8e.

Module Qz1a8f.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a45 Qz1a2a Qz14d5 Qz14d6 Qz1a28 Qze2f Qz1a16 Qz1a25 Qz44f Qz927 Qz330 Qz5d5 Qz14c4 Qz14ac Qz935 Qz173.
Import Qz1483 Qz1a17 Qz1a13 Qz1a15 Qzcfc Qz3de.
Import Qz1a8d Qz1a2e Qz1a2d Qz14d4 Qz1a2b Qz1514 Qz1a1f Qz1a27 Qz101e Qzc14 Qz148f Qz1a8e.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1490 Qz9b1.
Theorem reached_account_cache_packets {F}(start en s caller:state 64 F)cache ws lo hi h out:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->reached Qz1e.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
replay_source_tables en cache ->replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
lreach account_tail s account_table_site caller ->account_loop_graph caller h out(n2w 1) ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev.
destruct(account_tail_from_trie_frames start en s cache ws lo hi M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail)
as(handle & buf & Handle & Cache & Hash & Init).
unfold has_word in Handle;rewrite H in Handle;injection Handle as <-.
destruct Layout as(Low & _ & _ & Nibs & HashRoom & _).
assert(Early:key_workspace_end buf<=w2n cache)by(specialize(HashRoom buf Hash);unfold key_workspace_end;lia).
destruct Source as(bs & table & Ready & Size & Bsp & Slot & Items).
assert(Block:forall u,lreach account_tail s account_cache_loop u ->forall p,Qz14b0.account_alloc p=true ->normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h buf(n2w 1)(OutsideInterval(key_workspace_end buf)(w2n h)(w2n h+16)))p).
{ intros u Loop;apply(first_account_loop_insertions start en u cache h buf(n2w 1) M B En (ProofBatch0069.Qz151a.lexical_compose _ _ _ _ _ _ Tail Loop)Early).
unfold has_word;rewrite(lreach_lkeep (strlit "state_mpt") account_tail s account_cache_loop u ltac:(vm_compute;reflexivity) Loop);exact H. }
destruct(cache_packet_at_loop_site start en s caller cache h buf(n2w 1) M B Constants P S En Tail Cache ltac:(lia)
ltac:(intros ptr Found;pose proof(Nibs ptr Found);lia) Items Init Block Site)
as(top & root & live & kinds & row & Tab & G & Paths & Row & Apart).
destruct Prev as(prior & r & ns & ks & Prev & _).
pose proof(proj1(proj2 G))as Hash1;pose proof(proj1(proj2 Prev))as Hash2;rewrite Hash2 in Hash1;injection Hash1 as <-.
exists top,root,live,kinds,row;exact(conj Tab(conj G(conj Paths(conj Row Apart)))).
Qed.
End Qz1a8f.

Module Qz1a90.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a45 Qz1a2a Qz14d5 Qz14d6 Qz1a28 Qze2f Qz1a16 Qz1a25 Qz44f Qz927 Qz330 Qz5d5 Qz14c4 Qz14ac Qz935 Qz173.
Import Qz1483 Qz1a17 Qz1a13 Qz1a15 Qzcfc Qz3de.
Import Qz1a8d Qz1a2e Qz1a2d Qz14d4 Qz1a2b Qz1514 Qz1a1f Qz1a27 Qz101e Qzc14 Qz148f Qz1a8e.
Import Qz1a8f Qz14eb Qz14f5 Qz1a14.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_trie_entry_data {F}(start:state 64 F):Prop:=forall en,reached Qz1e.entry_call start replay en ->
exists ws cache lo hi,w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\heap_ptr_at en cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
w2n ws+8<=w2n cache /\hi<=w2n ws /\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\registered_witness_layout start en ws lo hi /\
replay_source_tables en cache /\replay_trie_table_frames en cache /\
forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args.
Theorem account_replay_from_entry_data {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
replay_trie_entry_data start ->replay_entry_writers start /\replay_account_packets start.
Proof.
intros M B Constants P S Facts;split.
- intros en At;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exists ws,cache,lo,hi;split;[exact Floor|split;[exact Room|split;[exact Hp|split;[exact Lim|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
exact(replay_registry_from_trie_frames start en ws cache lo hi M B Constants P S At Hp Al Lim Hi ltac:(lia) Layout Source Tables Trie).
- intros en s caller h out At Tail H Site Prev;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exact(reached_account_cache_packets start en s caller cache ws lo hi h out M B Constants P S At Floor ltac:(lia) Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev).
Qed.
End Qz1a90.

Module Qz1a91.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ec Qz14b1 Qz1268 Qz1011 Qz101e Qz101d Qzc14 Qz14e0 Qz2db Qz18 Qzeb3 Qz2ef.
Import Qz3b7.
Import Qz144e Qz19ed Qz19ee Qzcb8 Qz144c Qz19f0 Qz1453 Qze0 Qz1454 Qzc5b Qz19ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz19f1 Qz19f2 Qz1403 Qz19f3.
Import SourceSemantics.
Import Qz23 Qz19fe Qz19fb Qz19fc Qz140b Qz1400 Qz173 Qz450 Qzd41 Qz330 Qz5d5.
Local Opaque guestAst.
Theorem ordered_replay_from_beacon {F}(start entry:state 64 F):
mapped start ->reached Qz1e.entry_call start replay entry ->
(forall b sys,reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->ordered_live_replay_block start b) ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)replay_block_calls) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros M Visit Seed Calls.
assert(Assign:forall b,reached Qz1e.entry_call start beacon_call_site b ->forall p,block_index_assignment p=true ->
lexical_frame beacon_call_site b(ordered_live_replay_block start)p).
{ intros b _ p;destruct p;try discriminate;destruct v;try discriminate;cbn[block_index_assignment];intro Key;apply bool_decide_spec in Key;subst.
intros s t r _ E _ Own.
apply(ordered_replay_frame start t(state_frame t) eq_refl).
exact(bal_index_ordered_layout start s t _ r E(ordered_replay_frame start (state_frame s)s eq_refl Own)). }
destruct(reached_replay_layout_origin start entry(ordered_live_replay_block start) M Visit
(fun b sys At Path=>ordered_replay_frame start b (state_frame b) eq_refl(Seed b sys At Path)) Assign Calls)
as(before & upper & Layout & H & Out & Hp & Mem & D & B & G & Grow & Cap).
destruct(proj1(ordered_replay_frame start (state_frame before)before eq_refl Layout))as(top & ws & lo & hi & bs & storage & Old & Fields).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
exact(prepared_entry_from_allocation start before entry upper H Out Hp Mem D B G Grow Cap(ex_intro _ ws(ex_intro _ lo(ex_intro _ hi(ex_intro _ bs(ex_intro _ storage Fields)))))).
Qed.

Theorem initialized_layout_from_ordered_calls input ctxt s0 k entry:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_compute_state_root)entry ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros D start Visit U P Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Seed:forall b sys,reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->ordered_live_replay_block start b).
{ intros b sys At First;destruct(initialized_ordered_replay_block input ctxt s0 k sys 0 D (reached_trans _ _ _ _ _ _ At First)(N.le_0_l _)U P)
as(b' & hp & ws & lo & hi & bs & storage & At' & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as ->.
exact(ordered_block_from_layout start b' hp ws lo hi bs storage H Layout O). }
apply(ordered_replay_from_beacon start entry M Visit Seed).
exact(fun b At=>ordered_block_frames start b M(declaration_base _ _ _ D)U P At(Calls b At)).
Qed.
End Qz1a91.

Module Qz1a92.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1a45 Qz1a2a Qz14d5 Qz14d6 Qz1a28 Qze2f Qz1a16 Qz1a25 Qz44f Qz927 Qz330 Qz5d5 Qz14c4 Qz14ac Qz935 Qz173.
Import Qz1483 Qz1a17 Qz1a13 Qz1a15 Qzcfc Qz3de.
Import Qz1a8d Qz1a2e Qz1a2d Qz14d4 Qz1a2b Qz1514 Qz1a1f Qz1a27 Qz101e Qzc14 Qz148f Qz1a8e.
Import Qz1a8f Qz14eb Qz14f5 Qz1a14.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1a90 Qz1a55 Qz1a4a Qz1a71 Qz1029 Qz14e1 Qz1490 Qz4f Qz1a7f Qz1506 Qz1a2d Qz1a27 Qz1a8e Qz14d5 Qz14d4 Qz8ad Qz1515.
Import Qz148e.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[ProofBatch0079.Qz1a71.digest;account_digest_site].
Proof. vm_compute;reflexivity. Qed.

Theorem replay_live_digest_pool {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
checked_live_saved_pairs start ->replay_trie_entry_data start ->
forall node h en site caller args,reached Qz1e.entry_call start replay en ->
lreach replay en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,dv_pool caller hp live kinds /\live node.
Proof.
intros M B Constants P S Sites Entry node h en site caller args Outer At Here Case Cell NZ.
destruct(account_replay_from_entry_data start M B Constants P S Entry)as(Writers & Packets).
pose proof(replay_registry_from_writers start M B Constants P S Writers)as Registry.
assert(In:List.In site(List.filter root_call(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(Graph:witness_path_graph caller h).
{ rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct Case as[(_ & Local)|(Bad & _)];[|discriminate Bad].
destruct(storage_digest_has_graph start en caller M B P S Sites Registry Outer At)as(g & hp & out & root & live & kinds & H & G).
unfold has_word in Local,H;rewrite H in Local;injection Local as <-.
exists hp,out,root,(n2w 1),live,kinds;exact G.
- destruct Case as[(Bad & _)|(_ & Local)];[discriminate Bad|].
destruct(account_digest_reached_operation en caller At)as(s & Visit & Path & Mark).
destruct(Entry en Outer)as(ws & cache & lo & hi & Floor & Space & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
destruct(account_tail_from_trie_frames start en s cache ws lo hi M B Constants P S Outer Floor ltac:(lia) Hp Al Lim Fit Hi Ws Layout Source Tables Trie Visit)
as(g & out & H & _ & _ & hp & row & root & live & kinds & _ & _ & _ & G & Paths & _).
assert(Id:g=h)by(unfold has_word in Local,H;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0068.Qz14d5.account_checked)Path),H in Local;now injection Local);subst g.
destruct(account_frames_from_packets start M B Constants P S Sites Packets en s h out Outer Visit H)as(Plain & Opt).
destruct(account_tail_preservers start en s h out(n2w 1) M B Outer Visit H Plain Opt)as(Atomic & Bind).
assert(Same:forall a b:state 64 F,state_frame b=state_frame a ->account_loop_graph a h out(n2w 1) ->account_loop_graph b h out(n2w 1)).
{ intros a b E;change(account_loop_graph(state_frame a)h out(n2w 1) ->account_loop_graph(state_frame b)h out(n2w 1));now rewrite E. }
assert(Init:account_loop_graph s h out(n2w 1))by(exists hp,root,live,kinds;auto).
destruct(account_replay_at_operation s caller _ _ Same Atomic Bind Init Path Mark)as(endhp & r & l & k & Graph & _).
exists endhp,out,r,(n2w 1),l,k;exact Graph. }
destruct Graph as(hp & out & root & sec & live & kinds & H & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Valid & _).
rewrite Cell in Root;injection Root as <-.
exists hp,live,kinds;split;[apply dv_pool_memory;exact(conj H(conj Blocks(conj Fd Data)))|destruct Valid;congruence].
Qed.
End Qz1a92.

Module Qz1a93.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qz1a90 Qz1a2d Qz1a16 Qzcfc Qz3de Qz330 Qz5d5 Qz1506 Qz14fc Qz1a6e Qz1e Qz18 Qz8ad Qz14ef Qz6f8.
Open Scope N_scope.
Theorem replay_setters_from_entry_data {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
checked_live_saved_pairs start ->replay_trie_entry_data start ->witness_setters_owned start.
Proof.
intros M B Constants Driver Data.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M)Driver))as(P & S).
destruct(account_replay_from_entry_data start M B Constants P S Data)as(Entry & Packets).
pose proof(replay_registry_from_writers start M B Constants P S Entry)as Registry.
pose proof(account_frames_from_packets start M B Constants P S Driver Packets)as Accounts.
exact(replay_setters_from_storage_passes start M B P S Registry (checked_storage_deletion_frames start M B Driver)
(account_publications_from_loop start M B P S Registry Accounts)).
Qed.
End Qz1a93.

Module Qz1a94.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ec Qz14b1 Qz1268 Qz1011 Qz101e Qz101d Qzc14 Qz14e0 Qz2db Qz18 Qzeb3 Qz2ef.
Import Qz3b7.
Import Qz144e Qz19ed Qz19ee Qzcb8 Qz144c Qz19f0 Qz1453 Qze0 Qz1454 Qzc5b Qz19ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz19f1 Qz19f2 Qz1403 Qz19f3.
Import SourceSemantics.
Import Qz23 Qz19fe Qz19fb Qz19fc Qz140b Qz1400 Qz173 Qz450 Qzd41 Qz330 Qz5d5.
Local Opaque guestAst.
Import Qz1a8c Qz1a90 Qz1a91 Qz8ad Qz3de Qzcfc Qz6f8.
Theorem initialized_replay_data_from_block_writers input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
replay_trie_entry_data start.
Proof.
intros D start Sites Writers en En.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
destruct(initialized_layout_from_ordered_calls input ctxt s0 k en D En P S Writers)as(ws & lo & hi & bs & storage & upper & cache & Hp & Al & Cap & Out & Buf & Gap & Prepared).
pose proof Prepared as(_ & Low & Sp & Hi & Older & Ws & Layout & _).
exists ws,cache,lo,hi;split;[exact Low|split;[exact Sp|split;[exact Hp|split;[exact Al|split;[exact Cap|split;[lia|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]]].
exact(prepared_replay_history start en cache upper bs storage ws lo hi M B(installed_root_constants input ctxt s0 k D)P S Sites En Hp Al Cap Out Buf Gap Prepared).
Qed.
End Qz1a94.

Module Qz1a95.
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
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz19ec Qz14b1 Qz1268 Qz1011 Qz101e Qz101d Qzc14 Qz14e0 Qz2db Qz18 Qzeb3 Qz2ef.
Import Qz3b7.
Import Qz144e Qz19ed Qz19ee Qzcb8 Qz144c Qz19f0 Qz1453 Qze0 Qz1454 Qzc5b Qz19ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz19f1 Qz19f2 Qz1403 Qz19f3.
Import SourceSemantics.
Import Qz23 Qz19fe Qz19fb Qz19fc Qz140b Qz1400 Qz173 Qz450 Qzd41 Qz330 Qz5d5.
Local Opaque guestAst.
Import Qz1a8c Qz1a90 Qz1a91 Qz8ad Qz3de Qzcfc Qz6f8.
Import Qz1a92 Qz1a93 Qz14ef Qz1029 Qz1a94.
Theorem initialized_replay_ownership input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall b,reached Qz1e.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
witness_setters_owned start /\forall node h en site caller args,reached Qz1e.entry_call start replay en ->
lreach replay en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,dv_pool caller hp live kinds /\live node.
Proof.
intros D start Sites Writers.
pose proof(initialized_replay_data_from_block_writers input ctxt s0 k D Sites Writers)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
split;[exact(replay_setters_from_entry_data start M B (installed_root_constants input ctxt s0 k D)Sites Entry)|
exact(replay_live_digest_pool start M B (installed_root_constants input ctxt s0 k D)P S Sites Entry)].
Qed.
End Qz1a95.

Module Qz1a96.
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
Import Qzcf Qzb Qz76 Qzb7 Qz80 Qz1d6 Qz303 Qz2ad Qz2f5 Qz63 Qz1 Qz7f.
Import alignment.
Import Qz721 Qz855.
Import Qz858.
Import Qz859 Qz1ba Qzd52 Qz186d.
Definition capacity_message_table driver:=fold_left add_counted_call message_helpers
(message_seed_at driver |+(strlit "state_restore",restore_price journal_capacity)).
Local Opaque depth_table root_startup driver_allowance guest_table function_body guestAst normal_lookup.




Definition capacity_message_quote:=normal_lookup(capacity_message_table word_driver)(strlit "process_message_call").
End Qz1a96.

Module Qz1a97.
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
Import Qz8a8 Qz186c Qz60b Qz725 Qz721.
Import Qz186d.
Import Qz1a96.
Definition capacity_message:=Eval vm_compute in match capacity_message_quote with Some n=>n|None=>0 end.


Definition capacity_transaction_quote:=transaction_cost capacity_message incorporation_work.
Definition capacity_transaction:=Eval vm_compute in match capacity_transaction_quote with Some n=>n|None=>0 end.












Local Opaque normal_lookup message_table_at reached_budget transaction_cost block_work_total capacity_message capacity_transaction sorted_bal_price incorporation_work running_state_root counted_access_price.
End Qz1a97.

Module Qz1a98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze71.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import Qz1307.
Import Qz1305.
Import Qz1588 Qz4f5 Qze72.
Import Qzef.
Import Qze4.

Import Qz158d.

Import Qz158b.
Import Qz1586 Qz1587 Qz1589 Qz158a Qz158c Qz158e Qz158f Qz1590 Qzf26 Qzf2a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma linked_swap_positions_call {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(linked_frame_transfer u (set_locals (locals s) u) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl);exact(stack_swap_linked_return en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage M Fr eq_refl eq_refl Height FitsI FitsJ (linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem linked_guarded_swap {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped x ->frame_record ev ->has_word x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->evaluate(guarded_swap_suffix key a b,x)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(swap_limit key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[swap_limit eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(extended_swap_guard key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold extended_swap_guard;change(match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(swap_limit key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold guarded_swap_suffix in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(linked_frame_transfer x (empty_locals x) ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(positioned_swap_call a b,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(linked_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Flow).
* pose proof(linked_swap_positions_call x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first account storage Mx Fr A B Height ltac:(lia) ltac:(lia) Lx Swap Logic.I)as Lu.
exact(linked_phrase_flow extended_swap_end u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first account storage eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swapn_decode_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(swapn_decode,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "decode_single")=Some([(strlit "x",One)],(function_body guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold swapn_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_decode_single) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(decode_single_returns_byte en u imm v eq_refl Body)as(idx & -> & Small).
lazymatch type of E with context[evaluate(swapn_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "n")idx)by(reflexivity).
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(linked_guarded_swap x last ev rec (strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0) idx idx res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _) eq_refl Nval (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem swapn_read_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(swapn_read,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold swapn_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(shaped_one v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(swapn_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(swapn_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(swapn_decode_linked x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem op_swapn_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(function_body guestFn_op_swapn,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))swapn_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Flow).
- exact(swapn_read_linked x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ Charge M) Fr (linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
Theorem exchange_max_linked {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "n")i ->has_word s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_max,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_max,One)))by(vm_compute;reflexivity).
unfold exchange_max in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_max) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
pose proof(guest_select_body false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(exchange_suffix,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_suffix,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "mx")(select_word false i j))by(reflexivity).
assert(L:has_word x(strlit "n")i)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:has_word x(strlit "m")j)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(selected_nat false i j)as Bound;cbn iota in Bound.
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(linked_guarded_swap x last ev rec (strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")) i j (select_word false i j) res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(lia) ltac:(lia) L R (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem exchange_selected_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143) in has_word s(strlit "q")(word_lsr k 4) ->has_word s(strlit "r")(word_and k(n2w 15)) ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_selected,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold exchange_selected in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(exchange_branch,s))as[[err|]x]eqn:Branch in Run.
- injection Run as <- <-;exact(linked_phrase_flow exchange_branch s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live Branch Flow).
- pose proof(exchange_branch_positions s x _ _ Q R Branch)as Facts.
pose proof(exchange_positions_bounded imm Small)as Fit;unfold exchange_positions in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E & I & J);destruct Fit as(Bi & Bj);
exact(exchange_max_linked x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ Branch M) Fr I J Bi Bj (linked_frame_transfer s x ev rec bs pl rows n bo arr tx log builder msg fence first account storage E Live) Run Flow).
Qed.
Theorem exchange_locals_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_locals,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold exchange_locals in Run;destruct(ex_word_declaration _ _ _ _ _ _ _ K Run)as(t1 & E1 & F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ Q E1)as(t2 & E2 & F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(ex_word_declaration _ _ _ _ _ _ _ R E2)as(t3 & E3 & F3).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E3)as(t4 & E4 & F4).
destruct(ex_word_declaration _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) _ eq_refl E4)as(t5 & E5 & F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(linked_frame_transfer t5 t ev rec bs pl rows n bo arr tx log builder msg fence first account storage ltac:(congruence)).
exact(exchange_selected_linked s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Small eq_refl eq_refl (linked_frame_transfer s s5 ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Live) E5 Flow).
Qed.
Lemma exchange_decode_linked {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->has_word s(strlit "imm")imm ->w2n imm<256 ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_decode,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Imm Small Live E Good;unfold exchange_decode in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(exchange_guard,s))as[[err|]x]eqn:G in E.
- injection E as <- <-;exact(linked_phrase_flow exchange_guard s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[exchange_guard function_body guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_ && _)%bool in G|];discriminate.
- now injection G. }
exact(exchange_locals_linked s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first account storage M Fr Imm Small Live E Good).
Qed.
Theorem exchange_read_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(exchange_read,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP guest_table(strlit "code_imm")=Some([],(function_body guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold exchange_read in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(mapped_preserved _ _ _ _ Body M)).
assert(Eq:memory_globals u=memory_globals en).
{ apply(arithmetic_read_only_sound (arithmetic_reader 1)(arithmetic_reader_sound 1)(function_body guestFn_code_imm) ltac:(vm_compute;reflexivity) en u o (proj1 M) Body). }
assert(Lu:linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first account storage).
{ apply(linked_frame_same_data s u ev rec bs pl rows n bo arr tx log builder msg fence first account storage Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shapes in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Shapes as(S & T);apply bool_decide_spec in S,T.
destruct(code_immediate_byte en u v Body)as(imm & -> & Small).
lazymatch type of E with context[evaluate(exchange_decode,?st)]=>set(x:=st)in E end.
destruct(evaluate(exchange_decode,x))as[res last]eqn:Tail;injection E as <- <-.
assert(Nval:has_word x(strlit "imm")imm)by(reflexivity).
match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(linked_frame_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl)end.
exact(exchange_decode_linked x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first account storage Mu Fr Nval Small (linked_frame_transfer u x ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu) Tail Flow).
- injection E as <- <-;match goal with |- linked_frame_state ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(linked_frame_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first account storage eq_refl Lu)end.
Qed.
Theorem op_exchange_linked {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first account storage:
mapped s ->frame_record ev ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first account storage ->
evaluate(function_body guestFn_op_exchange,s)=(r,t) ->finish_or_error r ->linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first account storage.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))exchange_read,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Flow).
- exact(exchange_read_linked x t ev rec r bs pl rows n bo arr tx log builder msg fence first account storage (mapped_preserved _ _ _ _ Charge M) Fr (linked_phrase_flow _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first account storage (push_charge_checked _) M Fr Live Charge Logic.I) Run Flow).
Qed.
End Qz1a98.

Module Qz1a99.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qzf33 Qzf37 Qzf38 Qzf39 Qzf2e.
Import Qz1a98 Qz133c.
Theorem extended_swap_active_warm {F}(s t:state 64 F)b bs pl rows n bo arr tx log builder msg fence first:
(b=231 \/b=232) ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros Choices Fetch M (ev & rec & a & st & Fr & Low & Gap & Live) Call.
exists ev,rec,a,st;refine(conj Fr(conj Low(conj Gap _))).
apply(linked_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first a st Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Live)as Le.
destruct Choices as[E|E];subst b.
- apply(nullary_linked_dispatch en z (n2w 231)(strlit "op_swapn")(function_body guestFn_op_swapn) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; assert(H:FLOOKUP guest_table(strlit "op_swapn")=Some([],(function_body guestFn_op_swapn,One))) by(vm_compute;reflexivity);rewrite H;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;exact(op_swapn_linked entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body Good).
- apply(nullary_linked_dispatch en z (n2w 232)(strlit "op_exchange")(function_body guestFn_op_exchange) ev rec r bs pl rows n bo arr tx log builder msg fence first a st);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; assert(H:FLOOKUP guest_table(strlit "op_exchange")=Some([],(function_body guestFn_op_exchange,One))) by(vm_compute;reflexivity);rewrite H;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;exact(op_exchange_linked entry u ev rec result bs pl rows n bo arr tx log builder msg fence first a st M Fr (linked_frame_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first a st eq_refl Le) Body Good).
Qed.
End Qz1a99.

Module Qz1a9a.
Import Base Classical.
Import words.
Import Qz133c Qzf3a Qzf3b Qze6a Qzf26 Qze68 Qze6b.
Import panSem.
Open Scope N_scope.
Definition residual_warm_bytes:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.

(* Check only bytes outside the explicit residual list. *)
Definition covered_warm_byte(i:nat):=
if List.existsb (Nat.eqb i) residual_warm_bytes then true
else load_jump_byte_check (N.of_nat i).
Lemma warm_byte_coverage:List.forallb covered_warm_byte (List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem warm_residual_member {F}(s:state 64 F)(op:word 8):~warm_dispatch_case s op ->List.In(N.to_nat(w2n op)) residual_warm_bytes.
Proof.
intros Other.
pose proof warm_byte_coverage as Check.
apply List.forallb_forall with (x:=N.to_nat(w2n op)) in Check.
2:{ apply List.in_seq;pose proof(w2n_lt op)as Bound;change(w2n op<256)in Bound;lia. }
unfold covered_warm_byte in Check;rewrite N2Nat.id in Check.
destruct(List.existsb _ _)eqn:E.
- apply List.existsb_exists in E as(i & Inside & Equal).
apply Nat.eqb_eq in Equal;now rewrite Equal.
- exfalso;apply Other;left;now left.
Qed.
End Qz1a9a.

Module Qz1a9b.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz133c Qz471 Qz46d Qz325 Qz46c Qzf50 Qz2ee Qz462.
Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.


End Finish.
End Qz1a9b.

Module Qz1a9c.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz133c Qz471 Qz46d Qz325 Qz46c Qzf50 Qz2ee Qz462.
Import extra.
Import Qz473 Qze92 Qzf27 Qz18d Qz10 Qzb Qz1a9b.


Section Finish.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.




End Finish.
End Qz1a9c.

Module Qz1a9d.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz327 Qz133c.
Section Initialized.
Context {F:Type}.
Variable start:state 64 F.


End Initialized.
End Qz1a9d.

Module Qz1a9e.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz327 Qz133c.
Import Qz1a99 Qz1a9a Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325 Qz473.
Definition remaining_warm_opcode_bytes:=List.filter(fun i=>negb(Nat.eqb i 231 || Nat.eqb i 232))residual_warm_bytes.


Section DriverRows.
Context {F:Type}.
Variable head:state 64 F.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Let live:=@active_warm_driver F bs pl rows n bo arr tx log builder msg fence first.


End DriverRows.
End Qz1a9e.

Module Qz1a9f.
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
Import Qz5 Qz3 Qz81 Qze1 Qz64e Qz898 Qz419 Qz16f Qz629.
Import alignment.
Import Qz124c Qz124f Qz38b Qzbb3 Qz63 Qz697 Qz416 Qz414 Qz378.
Import Qz1251 Qz170 Qzc82 Qz16f Qz64e Qz898.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qzfda Qz159 ProtectedGlobal Qz876.
Import Qzca8 Qz31f Qz2ab Qzef.

Import Qz125a Qzc94 Qzc92 Qz4b4 Qzca9 Qz31e Qz32a.
Import Qz125b Qzca7 Qz624 Qzc8d Qz4a.
Import Qz1257 Qz125d Qz125c Qz125e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Division.
Variable wide:bool.
Let arith_body:=if wide then function_body guestFn_u256_mulmod else function_body guestFn_u256_divmod.
Example arith_writers_checked:effect_body loop_control(fun _ _=>false)(returning_tree product_writer 12)arith_body=true.
Proof. destruct wide;vm_compute;reflexivity. Qed.
Definition arith_operands {F}(en:state 64 F) (ws:word64):=
(forall u,reached arith_body en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) /\
(forall u,reached arith_body en Qz2ab.scan_body u ->exists buf m,
FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\has_word u(strlit "u")buf /\has_word u(strlit "m")m /\
divisor_nonzero u(strlit "d") /\w2n m<=16).
Theorem arith_word {F}(en z:state 64 F) ws a rv:
mapped en ->w2n ws+640<=w2n a ->arith_operands en ws ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound (Pack & Dig) Run.
assert(Front:returning_cell_calls arith_body en a product_writer).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look (function_body guestFn_u256_to_digits).
destruct(Pack _ At)as(p & Ptr & Fit).
apply(fixed_stores_sound _ _ _ digit_offsets u t p a (Some(panSem.Return v)) Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look (function_body guestFn_trap_with);exact(f_equal(fun mem=>mem a)(trap_memory u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look (function_body guestFn_digits_divmod).
destruct(Dig _ At)as(buf & m & W & U & L & N & Cap).
exact(packed_product_preserves_word u t ws buf m a v (path_mapped _ _ _ _ M At) W U L N Cap Bound Body). }
exact(checked_normal_effect_body _ en a (proj1 M) loop_control (fun _ _=>false)
(returning_tree product_writer 12)(returning_tree_sound _ _ en a (proj1 M) Front 12)(loop_control_cell _ en a)
ltac:(intros;discriminate) _ arith_writers_checked _ _ _ (reached_root _ _) Run Logic.I).
Qed.

Theorem arith_division_count {F}(en u:state 64 F):code en=guest_table ->
reached arith_body en Qz2ab.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ C
(ltac:(destruct wide;reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)arith_body=true) ltac:(destruct wide;reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(excluded_reach _ _ All arith_body _ _ _ C ltac:(destruct wide;reflexivity) At)as Good.
assert(Count:supported_digit_count args=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
change(negb(supported_digit_count args)=false)in Good;now apply negb_false_iff in Good. }
destruct(supported_digit_arguments st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2ab.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qz624 Qzc92.
Theorem arith_from_buffers {F}(en z:state 64 F) ws a rv:
mapped en ->FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached arith_body en (function_body guestFn_u256_to_digits)u ->
exists p,has_word u(strlit "p")p /\w2n p+64<=w2n ws+640) ->
(forall u,reached arith_body en Qz2ab.scan_body u ->divisor_nonzero u(strlit "d")) ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(arith_word en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(arith_division_count en u (proj1 M) R)as(buf & m & U & L & Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1 M)
(ltac:(destruct wide;reflexivity):keeps_key workspace_key post_workspace_function arith_body=true) R));exact W.
Qed.

Theorem arith_divisor_nonzero {F}(start en u:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start arith_body en ->
reached arith_body en Qz2ab.scan_body u ->divisor_nonzero u(strlit "d").
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)arith_body=true) ltac:(destruct wide;reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All & Safe & Four & Wide);pose proof(excluded_reach _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity) At)as Good.
assert(Sel:scalar_divisor_site p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with forbidden_scalar_divisor ?q=false=>change(negb(scalar_divisor_site q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(reached_selected _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=digits_callee false /\ packed_args=args)in Call;destruct Call as[_ <-].
exact(division_passes_divisor st(strlit "b")8 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_denominator_nonzero _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(reached_selected _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];
destruct Call as[_ <-];[exact(division_passes_divisor st(strlit "m")4 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_product_modulus true _ _ C Full))|
exact(division_passes_divisor st(strlit "m")16 _ _ _ (path_code _ _ C _ _ Full) Entry(reached_product_modulus false _ _ C Full))].
Qed.

Theorem reached_arithmetic_word {F}(start en z:state 64 F) ws a rv:
mapped start ->reached Qz1e.entry_call start arith_body en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(arith_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(arith_from_buffers en z ws a rv Me W Room);[|intros u R;exact(arith_divisor_nonzero start en u (proj1 M) Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark true)(fun _=>false)(fun f=>bool_decide(f=digits_callee true)) Decls Parents _ en u _ Ce
(ltac:(destruct wide;reflexivity):excludes_site(disallowed_parent(digits_body_mark true)(fun _=>false))(fun _=>true)arith_body=true) ltac:(destruct wide;reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All & Safe & Pack);pose proof(excluded_reach _ _ All arith_body _ _ _ Ce ltac:(destruct wide;reflexivity) At)as Good.
assert(Sel:all_pack_sites p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with forbidden_scalar_pack ?q=false=>change(negb(all_pack_sites q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)workspace_key=Some(ValWord ws))by
(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ Ce (ltac:(destruct wide;reflexivity):keeps_key workspace_key post_workspace_function arith_body=true) At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(reached_selected _ _ _ _ _ (proj1 M) Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]];
[exact(known_pack_range false start st args ls rt ws (proj1 M) Full Wst Call Entry Fit)|exact(known_pack_range true start st args ls rt ws (proj1 M) Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k & _ & P);pose proof(reached_selected _ _ _ _ _ (proj1 M) Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(product_pack_range k start st args ls rt ws (proj1 M) Full Wst Call Entry Fit).
Qed.

End Division.
End Qz1a9f.

Module Qz1aa0.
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
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621.
Import Qze31 Qzf01 Qzde Qz6f5 Qzf19 Qzf18 Qzf1a Qzf1c.
Import Qzdf7 Qzdef Qz9d Qze97 Qz670 Qzf1d Qzef6 Qzebc Qzeed Qzf0c.
Import Qz165b.
Lemma below_block_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_access_rows s hp child a b ->child_message_links s child msg ->frame_record child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child hp a b G R (proj1 L)(proj2 L))as(A & B).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(table_segment_above_prefix s hp r bs base len (proj1 Row) Seg Sep);lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).

assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[unfold child_access_rows;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import Qzf21 Qzf26 Qze6f Qze93 Qz8b1 Qz2c2 Qze92 Qz133c.
Theorem linked_below_block_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte W ((Ev & Cur & Empty & St) & G & (hp & Rows) & Links).
pose proof(below_block_child_rows s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt & Lt).
pose proof(runtime_below_block_frame s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Small;unfold gas_cell;apply W.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold startup_stack,active_child,empty_word,placed_stack in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qz1aa0.

Module Qz1aa1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1 Qz120d Qz1216 Qz101e Qz1217 Qz1010 Qz1218 Qz17b Qz17a Qz1219 Qzc9a Qz2ab Qzc99 Qzc92 Qz2ac.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1234 Qz8f Qz1c6 Qzc8d Qz2ab Qz4b4 Qzc97 Qzc98 Qz82 Qz18 Qz4d Qzc99 Qzc9a.
Import extra.
Import Qz1235 Qzc9b Qzdc9 Qzc92 Qzc8e Qz7 Qze3 Qze0 Qzc93 Qzc94 Qz1e Qz1236.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1a9f Qz1aa0 Qzf26 Qz2b5 Qz165e Qzcf2 Qz491 Qz624 Qz473.
Definition arithmetic_kernel(wide:bool):=if wide then function_body guestFn_u256_mulmod else function_body guestFn_u256_divmod.
Theorem reached_arithmetic_linked {F} wide(start s t:state 64 F) ev rec ws r bs pl rows n bo arr tx log builder msg fence first a b:
mapped start ->reached Qz1e.entry_call start(arithmetic_kernel wide)s ->frame_record ev ->
FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n bs ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(arithmetic_kernel wide,s)=(r,t) ->finish_or_error r ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros M At Fr Ws Fit L Run Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro key.
exact(full_globals_sound key _ (preserves_key_sound key 8)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t r C Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_below_block_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Gl Dom Byte);[|exact L].
intros addr Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(reached_arithmetic_word wide start s t ws addr rv M At Ws ltac:(lia) Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t _ C Run).
Qed.
End Qz1aa1.

Module Qz1aa2.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Definition division_boundary(f:mlstring):=stack_effect f || bool_decide(f=strlit "u256_divmod") || bool_decide(f=strlit "u256_mulmod").
Definition division_dispatch_check op:=opcode_effect_check division_boundary 5 op.
Section ArithmeticDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma arithmetic_stack_writer site f args:stack_effect f=true ->calls_here site f args ->
preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;pose proof(path_mapped _ _ _ _ M Root)as Ms.
intros x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_linked_memory x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first a b Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_linked_memory (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Ex Fr (linked_driver_same_data x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx) Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_linked_memory (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first a b Mx Fr Ex St Width (linked_driver_same_data x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Gx) Body Good).
Qed.
Lemma arithmetic_writer site f args:division_boundary f=true ->calls_here site f args ->
preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros B Here;unfold division_boundary in B;repeat rewrite orb_true_iff in B.
destruct B as[[Stack|Div]|Mul];[exact(arithmetic_stack_writer _ _ _ Stack Here)|apply bool_decide_spec in Div;subst f|apply bool_decide_spec in Mul;subst f];
intros x p ls rt o z Visit L Enter Run Good;
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C;
pose proof Enter as(vs & _ & Look & _).
- assert(Fn:FLOOKUP guest_table(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(arithmetic_kernel false,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s (arithmetic_kernel false)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
apply(reached_arithmetic_linked false start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M (reached_trans _ _ _ _ _ _ Root Entry) Fr);[|exact Fit|exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true) Entry));exact Ws.
- assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(arithmetic_kernel true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached frame_dispatch_call s (arithmetic_kernel true)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter]).
apply(reached_arithmetic_linked true start _ z ev rec ws o bs pl rows n bo arr tx log builder msg fence first a b M (reached_trans _ _ _ _ _ _ Root Entry) Fr);[|exact Fit|exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run|exact Good].
rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true) Entry));exact Ws.
Qed.
Theorem arithmetic_dispatch_frame (t:state 64 F) op:
division_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold division_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport division_boundary arithmetic_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End ArithmeticDispatch.
Example arithmetic_dispatch_bytes:List.forallb(fun i=>division_dispatch_check(n2w i))[4;5;6;7;9]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1aa2.

Module Qz1aa3.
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
Local Opaque evaluate guest_table guestAst.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz327 Qz133c.
Import Qz1a99 Qz1a9a Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325 Qz473.
Import Qz1a9e.
Import SourceSemantics.
Import Qz1aa2 Qz152b Qzc85 Qz450 Qz23 Qz624.
Definition arithmetic_warm_bytes:list N:=[4;5;6;7;9].
Definition after_arithmetic_bytes:=List.filter(fun i=>negb(existsb(N.eqb(N.of_nat i))arithmetic_warm_bytes))remaining_warm_opcode_bytes.




Theorem initialized_arithmetic_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->List.In(w2n op)arithmetic_warm_bytes ->
eval s frame_opcode_fetch=Some(ValWord(w2w (op:word 8))) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch (ev & rec & a & b & Fr & Lo & Gap & L) Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(block & ws & B & W & Fit).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ In)as Check.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(arithmetic_dispatch_frame start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr ws W Fit t _ Check Fetch Lo Gap L Call).
Qed.
End Qz1aa3.

Module Qz1aa4.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qz1483 Qz1010.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem checked_lexical_exit:invariant_check neutral_statement allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->launch_flow r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->calls_here site f args ->preserves_lexical_invocation root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(lreach_reached _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t (reached_root _ _) E)as(D & B);apply(Get t D B).
eapply(ProofBatch0068.Qz1483.lexical_check_sound root start Lift Same (proj1 mapped_start) allow Calls root Check start r t).
- constructor.
- exists start;auto.
- exact E.
- exact Flow.
Qed.
End effect_proof.
End Qz1aa4.

Module Qz1aa5.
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
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621.
Import Qze31 Qzf01 Qzde Qz6f5 Qzf19 Qzf18 Qzf1a Qzf1c.
Import Qzdef Qz9d Qze97 Qz670 Qzf1d Qzef6 Qzebc Qzeed Qzf0c.
Import Qz165b.
Import Qzf21 Qzf26 Qze6f Qze93 Qz8b1 Qz2c2 Qze92 Qz133c.
Import Qzf20 Qz16a Qz127d Qzdf7 Qz8f2.
Theorem linked_storage_key_return {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first a b ret:
frame_record ev ->code s=guest_table ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr C Key Ord ((Ev & Cur & Empty & St) & G & (hp & Rows) & Links) Run.
destruct Ord as(Lo & Hi).
destruct(storage_key_range s t (block_key_address bs)ret C Key ltac:(pose proof(w2n_lt tx);lia) Run)as(Gl & W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(key_buffer_child_rows s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr (conj Lo Hi) Dom Byte W)as(Rt & Lt).
pose proof(runtime_storage_key_frame s t _ _ _ _ _ _ _ _ _ _ _ _ G Lo Hi Gl Dom Byte W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Small;unfold gas_cell;apply W;right.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold startup_stack,active_child,empty_word,placed_stack in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qz1aa5.

Module Qz1aa6.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa5 Qz6ac Qz8f2 Qzcca Qz17d Qz165e.
Definition sk_boundary(f:mlstring):=bool_decide(f=strlit "sk_make").
Section TransientRead.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis Ms:mapped s.
Hypothesis Fr:frame_record ev.
Hypothesis Order:storage_key_order bs tx.
Hypothesis Keys:forall q u,reached frame_dispatch_call s q u ->installed_key_address u.
Lemma transient_storage_read:preserves_phrase frame_dispatch_call s P (function_body guestFn_get_transient_storage).
Proof.
refine(checked_effects_sound frame_dispatch_call s P (fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b) sk_boundary _ Ms _ _).
2:vm_compute;reflexivity.
intros site f args Check Here x p ls rt r z At L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(path_code _ _ (proj1 Ms) _ _ At)as C.
assert(D:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look)as ->.
destruct(Keys _ _ At)as(bs' & B & K).
pose proof L as(_ & (hp & old & fresh & warm & Ptr & Al & Limit & BsF & TxF & Mf & Top & First & Bs & _) & _).
rewrite Bs in B;injection B as <-.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- apply(linked_storage_key_return (set_locals ls(dec_clock x)) z ev rec bs pl rows n bo arr tx log builder msg fence first a b ret Fr C K Order);[exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)|exact Run].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_sk_make) ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x)) z _ C Run).
Qed.
End TransientRead.
End Qz1aa6.

Module Qz1aa7.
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
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz17a Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz100d Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* No syntactic call to f anywhere in a program (handlers included). *)
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with
|Dec _ _ _ b|While _ b=>nocall f b
|Seq a b|If _ a b=>nocall f a && nocall f b
|DecCall _ _ g _ b=>negb(bool_decide(g=f)) && nocall f b
|panLang.Call k g _=>negb(bool_decide(g=f)) && match k with Some(_,Some(_,(_,h)))=>nocall f h |_=>true end
|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F) q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F) q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~calls_here q f args.
Proof.
destruct q;cbn[nocall calls_here];intros N H;try exact H;destruct H as[-> _];apply andb_true_iff in N as[N _];
rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F) q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p /\u=s) \/exists v,eval s e=Some v /\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r & w & L & R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
(* A global key along the prefix: callees that preserve it, and the local continuation state. *)
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F) k v:code s=guest_table ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->
FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key /\code(set_var k v(set_locals(locals s)z))=guest_table.
Proof.
intros C(vs & _ & L & _)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(preserves_key_sound key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Import Qz1019 Qz1aa0 Qzf26 Qz17d Qz165e Qz473.
Theorem storage_opcode_key_write {F} fn(e u z:state 64 F) q args body ls rt r(ev rec kb:word 64) bs pl rows n bo arr tx log builder msg fence first a b:
List.In fn key_handlers ->code e=guest_table ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
frame_record ev ->lreach(function_body fn)e q u ->calls_here q(strlit "u256_to_be32")args ->entry_call u(strlit "u256_to_be32")args body ls rt ->
let en:=set_locals ls(dec_clock u) in
linked_frame_state en ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(body,en)=(r,z) ->finish_or_error r ->linked_frame_state z ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros In C Kb Bound Fr R Here En en Live Run Flow;unfold en in *.
assert(Cu:code u=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(key_window fn e u q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock u))=guest_table)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:has_word entry output_key kb)by(unfold entry,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(u256_writes entry z kb rv Ce Out ltac:(pose proof(w2n_lt bs);lia) Run)as(Gl & W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_below_block_frame entry z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[intros;apply W;right;lia|exact Live].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_u256_to_be32) ltac:(vm_compute;reflexivity) _ z _ Ce Run).
Qed.
End Qz1aa7.

Module Qz1aa8.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz1aa4 Qz1aa6 Qz60c Qz1483 Qz1010 Qz1019 Qz1aa7 Qzcca.
Definition tload_callees f:=stack_effect f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example tload_callees_checked:invariant_check neutral_statement tload_callees(function_body guestFn_op_tload)=true.
Proof. vm_compute;reflexivity. Qed.
Section Tload.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Order:storage_key_order bs tx.
Hypothesis Keys:forall q u,reached frame_dispatch_call s q u ->installed_key_address u.
Theorem tload_body_linked e kb:
reached frame_dispatch_call s (function_body guestFn_op_tload)e ->
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n bs ->
forall r z,P e ->evaluate(function_body guestFn_op_tload,e)=(r,z) ->launch_flow r ->P z.
Proof.
intros At Kb Fit;pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(path_mapped _ _ _ _ Ms At)as Me.
refine(checked_lexical_exit _ e P (fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b) tload_callees _ Me tload_callees_checked).
Unshelve.
intros site f args Check Here x p ls rt o z Reach L En Run Flow.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Reach))as Visit.
unfold tload_callees in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Emit]|Get].
- exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here x p ls rt o z Visit L En Run Flow).
- apply bool_decide_spec in Emit;subst f.
exact(storage_opcode_key_write guestFn_op_tload e x z site args p ls rt o ev rec kb bs pl rows n bo arr tx log builder msg fence first a b (or_intror(or_intror(or_introl eq_refl))) (proj1 Me) Kb Fit Fr Reach Here En (linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L) Run Flow).
- apply bool_decide_spec in Get;subst f.
assert(D:FLOOKUP guest_table(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Ms) _ _ Visit) D Look)as ->.
eapply(transient_storage_read s ev rec bs pl rows n bo arr tx log builder msg fence first a b Ms Fr Order Keys).
+ eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En].
+ exact(linked_frame_transfer x (set_locals ls(dec_clock x)) ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
+ exact Run.
+ destruct o;exact Flow || exact Logic.I.
Qed.
End Tload.
End Qz1aa8.

Module Qz1aa9.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz1aa8 Qzcca Qz138e Qz138d.
Definition tload_boundary(f:mlstring):=bool_decide(f=strlit "op_tload").
Definition tload_dispatch_check op:=opcode_effect_check tload_boundary 1 op.
Example tload_dispatch_checked:tload_dispatch_check(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Section TloadDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Order:storage_key_order bs tx.
Hypothesis Keys:forall q u,reached frame_dispatch_call s q u ->installed_key_address u.
Variable kb:word 64.
Hypothesis Kb:FLOOKUP(globals s)evm_key_name=Some(ValWord kb).
Hypothesis Fit:w2n kb+32<=w2n bs.
Lemma tload_writer site f args:tload_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here x p ls rt o z Visit L En Run Flow;apply bool_decide_spec in Check;subst f.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cs.
assert(D:FLOOKUP guest_table(strlit "op_tload")=Some([],(function_body guestFn_op_tload,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Cs _ _ Visit) D Look)as ->.
set(e:=set_locals ls(dec_clock x))in *.
assert(At:reached frame_dispatch_call s (function_body guestFn_op_tload)e)by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]).
refine(tload_body_linked start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr Order Keys e kb At _ Fit o z (linked_frame_transfer x e ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L) Run _).
- change(FLOOKUP(globals e)evm_key_name=Some(ValWord kb));rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) _ _ _ _ Cs (eq_refl:keeps_key evm_key_name key_after_init_calls frame_dispatch_call=true) At));exact Kb.
- destruct o;exact Flow || exact Logic.I.
Qed.
Theorem tload_dispatch_frame (t:state 64 F) op:
tload_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold tload_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport tload_boundary tload_writer Ms 1) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End TloadDispatch.
End Qz1aa9.

Module Qz1aaa.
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
Import Qz3ac Qz6ab Qz6ad Qz600 Qz3ad Qz333 Qz5bf.
Local Abbreviation txkey:=(strlit "ts").
Definition tx_alloc_mark:=buffer_alloc_mark txkey 72.
Definition tx_foreign:=foreign_buffer_update txkey 72.
Example tx_attempt_checks:
forallb(excluded_entry tx_foreign after_init_name)(functions guestAst)=true /\
excludes_site tx_foreign after_init_name initialized_attempt_tail=true /\
forallb(excluded_entry tx_alloc_mark Qz3ad.writer_family)(functions guestAst)=true /\
forallb(entry_ok txkey Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition zero_or_after(low:N)(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g txkey=Some(ValWord w) /\(w=n2w 0 \/low<=w2n w).
Lemma tx_alloc_above {F}(s:state 64 F) low:code s=guest_table ->pointer_property(above_floor low)s ->global_post (zero_or_after low) 0 (buffer_alloc txkey 72) s.
Proof.
intros C (hp & Hp & Floor) r t Run Ok Low (old & Old & OldRange).
unfold buffer_alloc in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in Run.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 72)]) as[[p [ls rt]]|] eqn:L;[|injection Run as <- <-;contradiction].
destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals ls(dec_clock s))) as[res fin] eqn:Body.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(proj2(proj2(proj2 tx_attempt_checks)))as Callees.
assert(G:FLOOKUP(globals fin)txkey=Some(ValWord old)).
{ lazymatch type of Body with evaluate(?body,?entry)=_=>rewrite(run_keeps_key _ _ Callees (body,entry) C ltac:(apply(lookup_guest_entry _ _ _ _ _ _ Callees alloc_lookup_fields);reflexivity) _ _ Body);exact Old end. }
destruct res as[[| | | |v|tag ex|event]|];try solve[injection Run as <- <-;contradiction || (exists old;split;assumption)].
destruct(negb _) in Run;[injection Run as <- <-;contradiction|];destruct(is_valid_value _ _ _ _) in Run;[injection Run as <- <-|injection Run as <- <-;contradiction].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(heap_alloc_return entry fin (n2w 72) v C eq_refl Body) as(ptr & Start & Space & End & -> & _) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr)) in Start;rewrite Hp in Start;injection Start as <-.
exists hp;split;[cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|right;exact(proj1 Floor)].
Qed.
Theorem tx_floor_in_attempt {F}(st:state 64 F) low:code st=guest_table ->pointer_property(above_floor low)st ->
FLOOKUP(globals st)txkey=Some(ValWord(n2w 0)) ->forall p s,reached initialized_attempt_tail st p s ->zero_or_after low(globals s).
Proof.
intros C Floor Zero;destruct tx_attempt_checks as(Closed & Safe & Obs & Callees).
apply(global_at_sites [txkey] (zero_or_after low)).
- intros g h Same(w & W & Bound);exists w;rewrite(Same _ (or_introl eq_refl));auto.
- exact C.
- intros p s At Simple;pose proof(excluded_reach _ _ Closed _ _ _ _ C Safe At)as Good.
unfold tx_foreign,foreign_buffer_update in Good;rewrite Simple in Good;cbn [negb andb]in Good.
destruct(keeps_key txkey(fun _=>true)p)eqn:Keeps;[left;intros k [<-|[]];exact Keeps|right].
assert(Mark:tx_alloc_mark p=true)by(unfold tx_alloc_mark;destruct(buffer_alloc_mark txkey 72 p);[reflexivity|discriminate Good]).
pose proof(buffer_alloc_exact _ _ _ Mark)as E;subst p.
apply tx_alloc_above;[exact(path_code _ _ C _ _ At)|].
exact(observed_output_floor tx_alloc_mark initialized_attempt_tail st s _ low Obs C (proj1(proj2 initialized_tail_checked)) Floor At Mark).
- exists(n2w 0);auto.
Qed.
End Qz1aaa.

Module Qz1aab.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz44f Qz2ac.
Import Qz8ec Qzbe7 Qz624.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import alignment.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition tx_zero_suffix:prog 64:=Seq(Assign Global(strlit "ts")(Const(n2w 0)))(panLang.Return(Const(n2w 0))).
Definition tx_zero_mark(p:prog 64):=match p with Seq(Assign Global k _) _=>bool_decide(k=strlit "ts")|_=>false end.
Example tx_zero_reached:prefix_target tx_zero_mark [] (function_body guestFn_state_init)=Some tx_zero_suffix.
Proof. vm_compute;reflexivity. Qed.
Lemma state_init_tx_zero {F}(s t:state 64 F) ret:evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord(n2w 0)).
Proof.
intro Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ tx_zero_reached root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl;rewrite Gl.
destruct(returning_sequence (Assign Global(strlit "ts")(Const(n2w 0))) _ u last ret eq_refl Whole)as(e & T & Done).
change(evaluate(panLang.Return(Const(n2w 0)),e)=(Some(panSem.Return ret),last))in Done;rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T;cbn[evaluate_body eval]in T;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T].
cbn[empty_locals set_locals set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem initialized_attempt_tx_zero input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->FLOOKUP(globals st)(strlit "ts")=Some(ValWord(n2w 0)).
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
exact(state_init_tx_zero _ _ _ Run).
Qed.
End Qz1aab.

Module Qz1aac.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz44f Qz2ac.
Import Qz8ec Qzbe7 Qz624.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import alignment.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1aaa Qz1aab Qzcca Qzd52 Qzd54 Qz8f2 Qz10d5 Qzdf7.
Theorem initialized_dispatch_key_order input ctxt s0 k s bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->w2n bs<=w2n heap_limit ->storage_key_order bs tx.
Proof.
intros D start Site Bs Ts Fit Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(block & B & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) From))in Bs;rewrite B in Bs;injection Bs as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D) Visit)as(buf & log & stop & (Buf & J & Cap & Pt) & Pre & Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as <-.
assert(Floor:pointer_property(above_floor(w2n(block_key_address block)+64))st).
{ exists stop;split;[exact Pt|unfold above_floor;lia]. }
destruct(tx_floor_in_attempt st _ Cs Floor (initialized_attempt_tx_zero input ctxt s0 k st D Visit) _ _ From)as(w & W & Bound).
rewrite Ts in W;injection W as <-;split;[exact(block_key_above_record _ Limit)|].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Fit;lia|exact Ok].
Qed.
End Qz1aac.

Module Qz1aad.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz44f Qz2ac.
Import Qz8ec Qzbe7 Qz624.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import alignment.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzcca.
Theorem initialized_dispatch_storage_key input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->
reached frame_dispatch_call s p u ->installed_key_address u.
Proof.
intros D start Site Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qz1aad.

Module Qz1aae.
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
Local Opaque evaluate guest_table guestAst.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz327 Qz133c.
Import Qz1a99 Qz1a9a Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325 Qz473.
Import Qz1a9e.
Import SourceSemantics.
Import Qz1aa2 Qz152b Qzc85 Qz450 Qz23 Qz624.
Import Qz1aa3 Qz1aa9 Qz1aac Qz152c Qz1aad.
Definition after_tload_bytes:=List.filter(fun i=>negb(N.eqb(N.of_nat i)92))after_arithmetic_bytes.




Theorem initialized_tload_warm input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->w2n op=92 ->
eval s frame_opcode_fetch=Some(ValWord(w2w (op:word 8))) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start Site In Fetch (ev & rec & a & b & Fr & Lo & Gap & L) Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(block & key & Al & B & K & Space).
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BsF ltac:(lia))as Ord.
assert(Op:w2w op=(n2w 92:word 64))by(unfold w2w;now rewrite In).
rewrite Op in Fetch.
exists ev,rec,a,b;refine(conj Fr(conj Lo(conj Gap _))).
exact(tload_dispatch_frame start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Site Fr Ord (fun q u=>initialized_dispatch_storage_key input ctxt s0 k s q u D Site) key K ltac:(lia) t _ tload_dispatch_checked Fetch Lo Gap L Call).
Qed.
End Qz1aae.

Module Qz1aaf.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qzd5d Qz6a4 Qz8f2.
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
Import Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qz670 Qzd60 Qz6a8 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Lemma table_segment_above_block {F}(s:state 64 F)hp r (bs:word 64) base len:
reusable_instance_ready s hp r ->instance_segments r base len ->
segment_apart(n2w 88)(w2n bs+80-88)base len ->w2n bs+80<=w2n base.
Proof.
intros(Base & Width & Wide & Rep) Seg Sep.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma runtime_block_fields_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Gl Dom Byte Fields W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len (message_prefix_region bs pl rows n bo arr tx log builder fence first) Seg).
pose proof(table_segment_above_block s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End Qz1aaf.

Module Qz1ab0.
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
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621.
Import Qze31 Qzf01 Qzde Qz6f5 Qzf19 Qzf18 Qzf1a Qzf1c.
Import Qzdf7 Qzdef Qz9d Qze97 Qz670 Qzf1d Qzef6 Qzebc Qzeed Qzf0c.
Import Qz165b.
Import Qz1aaf.
Lemma block_fields_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
child_access_rows s hp child a b ->child_message_links s child msg ->frame_record child ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child hp a b G R (proj1 L)(proj2 L))as(A & B).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_prefix_region bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(table_segment_above_block s hp r bs base len (proj1 Row) Seg Sep);lia. }
pose proof G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _).

assert(KeepC:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Around;destruct Fr as(Floor & End & _);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Around;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
split;[unfold child_access_rows;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import Qzf21 Qzf26 Qze6f Qze93 Qz8b1 Qz2c2 Qze92 Qz133c.
Theorem linked_block_fields_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte Fields W ((Ev & Cur & Empty & St) & G & (hp & Rows) & Links).
pose proof(block_fields_child_rows s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt & Lt).
pose proof(runtime_block_fields_frame s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte Fields W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Small;unfold gas_cell;apply W.
destruct G as(h & _ & _ & _ & _ & _ & Limit & BsF & TxF & Mf & Top & First & _);destruct Fr as(Floor & End & _).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold startup_stack,active_child,empty_word,placed_stack in *;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End Qz1ab0.

Module Qz1ab1.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1ab0 Qz1612 Qz6a5 Qz1aa2 Qz2ef Qz17d Qz165e Qz6aa Qz6a8 Qzc0c.
Definition ancestor_boundary f:=stack_effect f || bool_decide(f=strlit "track_ancestor_access").
Definition ancestor_dispatch_check op:=opcode_effect_check ancestor_boundary 5 op.
Example ancestor_byte_checked:ancestor_dispatch_check(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section AncestorDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Lemma ancestor_writer site f args:ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Stack|Action];[exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here)|].
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(D:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- pose proof L as(_ & (hp & old & fresh & warm & Ptr & A & Limit & BsF & TxF & Mf & Top & First & Bs & _) & _).
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(ancestor_return_word_frame en z bs off (n2w 0) ret Bs Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia) Run)as(Gl & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_block_fields_frame en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte).
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Off:record_offset row<=72)by lia.
refine(proj2(ancestor_return_word_frame en z bs off _ ret Bs Of Bound _ Run));rewrite frame_slot_offset by lia;lia.
+ intros addr Above;assert(Away:w2n bs+72<=w2n addr)by lia;exact(proj2(ancestor_return_word_frame en z bs off addr ret Bs Of Bound (or_intror Away) Run)).
+ exact(linked_frame_transfer x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_track_ancestor_access) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
Theorem ancestor_dispatch_frame (t:state 64 F) op:
ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport ancestor_boundary ancestor_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End AncestorDispatch.
End Qz1ab1.

Module Qz1ab2.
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
Local Opaque evaluate guest_table guestAst.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf46 Qz1b4 Qz8b1 Qzf Qzf52 Qzf28 Qze6a Qzf26 Qzf51 Qzf21.
Import Qz327 Qz133c.
Import Qz1a99 Qz1a9a Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325 Qz473.
Import Qz1a9e.
Import SourceSemantics.
Import Qz1aa2 Qz152b Qzc85 Qz450 Qz23 Qz624.
Import Qz1aa3 Qz1aa9 Qz1aac Qz152c Qz1aad.
Definition byte_startup_obligations (bytes:list nat) {F}(start:state 64 F):Prop:=
forall x y,reached Qz1e.entry_call start process_launch_tail x ->evaluate(start_call,x)=(None,y) ->
exists bs pl rows n bo arr tx log builder msg fence first,
let live:=active_warm_driver bs pl rows n bo arr tx log builder msg fence first in
live y /\ forall head,reached Qz1e.entry_call start driver head ->state_frame head=state_frame y ->
(forall s ep,reached driver head frame_finish_select s ->has_word s(strlit "done")(n2w 1) ->live s ->
evaluate(epilogue_call,s)=(None,ep) ->~unchanged_epilogue_entry s ->live ep) /\
(forall en r z,reached driver head finish_body en ->live en ->
evaluate(finish_body,en)=(r,z) ->finish_or_error r ->live z) /\
(forall s t(op:word 8),reached driver head frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
List.In(N.to_nat(w2n op))bytes ->~warm_dispatch_case s op ->
evaluate(frame_dispatch_call,s)=(None,t) ->live s ->live t).
Definition without_byte(bytes:list nat)(done:N):=List.filter(fun i=>negb(N.eqb(N.of_nat i)done))bytes.
End Qz1ab2.

Module Qz1ab3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Definition after_ancestor_bytes:=without_byte after_tload_bytes 64.
End Qz1ab3.

Module Qz1ab4.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz49 Qz165e.
Definition trap_boundary f:=division_boundary f || bool_decide(f=strlit "trap_with").
Definition trap_dispatch_check op:=opcode_effect_check trap_boundary 5 op.
Section TrapDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma trap_writer site f args:trap_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(arithmetic_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr ws Ws Fit site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C trap_lookup Look)as ->.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction;exfalso.
- exact(trap_excludes_return _ _ _ Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 1) (function_body guestFn_trap_with) ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x)) z _ C Run).
Qed.
Theorem trap_dispatch_frame (t:state 64 F) op:
trap_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold trap_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport trap_boundary trap_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End TrapDispatch.
Example blobbasefee_checked:trap_dispatch_check(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1ab4.

Module Qz1ab5.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Definition after_blob_bytes:=without_byte after_ancestor_bytes 74.
End Qz1ab5.

Module Qz1ab6.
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
Import Qz5 Qz3 Qz81 Qze1 Qz64e Qz898 Qz419 Qz16f Qz629.
Import alignment.
Import Qz124c Qz124f Qz38b Qzbb3 Qz63 Qz697 Qz416 Qz414 Qz378.
Import Qz1251 Qz170 Qzc82 Qz16f Qz64e Qz898.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qzfda Qz159 ProtectedGlobal Qz876.
Import Qzca8 Qz31f Qz2ab Qzef.

Import Qz125a Qzc94 Qzc92 Qz4b4 Qzca9 Qz31e Qz32a.
Import Qz125b Qzca7 Qz624 Qzc8d Qz4a.
Import Qz1257 Qz125d Qz125c Qz125e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1236 Qz125a Qzca7 Qz125b Qz1259.
Definition add_path:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example add_path_checked:unique_route add_path(product_tail_mark 10)(function_body guestFn_u256_addmod)(product_tail 10) /\branch_slot_route(strlit "m")add_path(function_body guestFn_u256_addmod)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem add_reached_modulus {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start(product_tail 10)s ->divisor_nonzero s(strlit "m").
Proof.
intros C At;destruct add_path_checked as(U & Slot).
destruct(recover_route _ _ _ _ _ _ U C At)as(v & V & Path).
pose proof(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ C _ _ V) Path)as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(product_zero_guard,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(passed_product_guard _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
Definition division_invocation(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=digits_callee false)|_=>false end.
Example four_division_sites:guest_sites division_invocation Qz1e.entry_call=[packed_call_site;product_tail 10;product_tail 4;product_tail 16].
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_digit_operands {F}(start u:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start(digits_body false)u ->exists m,has_word u(strlit "m")m /\w2n m<=16 /\divisor_nonzero u(strlit "d").
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents Qz1e.entry_call start u _ C eq_refl eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:division_invocation p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(reached_selected _ _ _ _ _ C At Mk)as In;rewrite four_division_sites in In;destruct In as[<-|[<-|[<-|[<-|[]]]]].
- change(strlit "digits_divmod"=digits_callee false /\ packed_args=args)in Call;destruct Call as[_ <-].
destruct(digits_entry st(strlit "b")(n2w 8)_ ls rt (path_code _ _ C _ _ At)(reached_denominator_nonzero _ _ C At) Entry)as(_ & L & N);exists(n2w 8);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(digits_entry st(strlit "m")(n2w 10)_ ls rt (path_code _ _ C _ _ At)(add_reached_modulus start st C At) Entry)as(_ & L & N);exists(n2w 10);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(digits_entry st(strlit "m")(n2w 4)_ ls rt (path_code _ _ C _ _ At)(reached_product_modulus true start st C At) Entry)as(_ & L & N);exists(n2w 4);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_ <-];destruct(digits_entry st(strlit "m")(n2w 16)_ ls rt (path_code _ _ C _ _ At)(reached_product_modulus false start st C At) Entry)as(_ & L & N);exists(n2w 16);split;[exact L|split;[vm_compute;discriminate|exact N]].
Qed.
End Qz1ab6.

Module Qz1ab7.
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
Import Qz5 Qz3 Qz81 Qze1 Qz64e Qz898 Qz419 Qz16f Qz629.
Import alignment.
Import Qz124c Qz124f Qz38b Qzbb3 Qz63 Qz697 Qz416 Qz414 Qz378.
Import Qz1251 Qz170 Qzc82 Qz16f Qz64e Qz898.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qzfda Qz159 ProtectedGlobal Qz876.
Import Qzca8 Qz31f Qz2ab Qzef.

Import Qz125a Qzc94 Qzc92 Qz4b4 Qzca9 Qz31e Qz32a.
Import Qz125b Qzca7 Qz624 Qzc8d Qz4a.
Import Qz1257 Qz125d Qz125c Qz125e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz125f Qz1260 Qz1ab6 Qz1a9f Qz624 Qz2ab Qzc93 Qzc92.

Definition add_store de dv:=add_mark add_high_one(panLang.Store de dv)||add_mark add_high_zero(panLang.Store de dv).
Example add_body_checked:effect_body loop_control add_store(returning_tree product_writer 12)(function_body guestFn_u256_addmod)=true.
Proof. vm_compute;reflexivity. Qed.
Example high_add_sites k:guest_sites(add_mark(if k:bool then add_high_one else add_high_zero))Qz1e.entry_call=[add_site_body(if k then add_high_one else add_high_zero)].
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma add_high_word {F} k(start s t:state 64 F)ws addr r:
let site:=add_site_body(if k:bool then add_high_one else add_high_zero)in
code start=guest_table ->reached Qz1e.entry_call start site s ->FLOOKUP(globals s)workspace_key=Some(ValWord ws) ->
w2n ws+640<=w2n addr ->evaluate(site,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros site C At W Bound Run.
pose proof(add_site_pointer _ start s ws C At W)as U.
set(off:=if k then 64 else 72);set(v:=if k then 1 else 0).
assert(Shape:site=panLang.Store(Op asm.Add[Var Local(strlit "u");Const(n2w off)])(Const(n2w v)))by(destruct k;reflexivity);rewrite Shape in Run.
assert(Ad:eval s (Op asm.Add[Var Local(strlit "u");Const(n2w off)])=Some(ValWord((ws+n2w 424)+n2w off)%w)).
{ apply(fixed_address (strlit "u") _ off s _);[destruct k;reflexivity|exact U]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ad in Run;cbn[eval ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec _)in Run;[injection Run as <- <-|injection Run as <- <-;reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Ne];[|reflexivity].
exfalso;apply(f_equal w2n)in Eq;assert(S:off<=72)by(destruct k;vm_compute;discriminate);pose proof(w2n_lt addr);rewrite !frame_slot_offset in Eq by(rewrite ?frame_slot_offset by lia;lia);lia.
Qed.
End Qz1ab7.

Module Qz1ab8.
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
Import Qz5 Qz3 Qz81 Qze1 Qz64e Qz898 Qz419 Qz16f Qz629.
Import alignment.
Import Qz124c Qz124f Qz38b Qzbb3 Qz63 Qz697 Qz416 Qz414 Qz378.
Import Qz1251 Qz170 Qzc82 Qz16f Qz64e Qz898.
Import Qz1e Qz81 Qz318 Qz44a Qz18 Qz608 Qz44f Qz44e Qz41a Qz453 Qz44d Qz44b Qz1253 Qz1014 Qz1254 Qz3b8 Qz4f9 Qz1 Qz5 Qz3 Qz67 Qz4f Qz2ef Qz8f Qz2ac.
Import Qz7 Qz625 Qz927 Qz1c3 Qzfdf Qz3ab Qz7c1 Qz3ae Qz3ac Qz2db Qz23 Qz450 Qz17c Qze1 Qze3 Qz55 Qz382 Qz31b.
Import Qz1255 Qz1256 Qz5f7 Qz5d5 Qzfda Qz159 ProtectedGlobal Qz876.
Import Qzca8 Qz31f Qz2ab Qzef.

Import Qz125a Qzc94 Qzc92 Qz4b4 Qzca9 Qz31e Qz32a.
Import Qz125b Qzca7 Qz624 Qzc8d Qz4a.
Import Qz1257 Qz125d Qz125c Qz125e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz125f Qz1ab7 Qz1260 Qz1ab6 Qz1a9f Qz624 Qz2ab Qzc93 Qzc92.
Theorem global_division_count {F}(en u:state 64 F):code en=guest_table ->
reached Qz1e.entry_call en Qz2ab.scan_body u ->exists buf m,has_word u(strlit "u")buf /\has_word u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(reached_incoming (digits_body_mark false)(fun _=>false)(fun f=>bool_decide(f=digits_callee false)) Decls Parents _ en u _ C
(ltac:(reflexivity):excludes_site(disallowed_parent(digits_body_mark false)(fun _=>false))(fun _=>true)Qz1e.entry_call=true) ltac:(reflexivity) R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(excluded_reach _ _ All Qz1e.entry_call _ _ _ C ltac:(reflexivity) At)as Good.
assert(Count:supported_digit_count args=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];
change(negb(supported_digit_count args)=false)in Good;now apply negb_false_iff in Good. }
destruct(supported_digit_arguments st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some(scan_params,(Qz2ab.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(path_code _ _ C _ _ At)in Lookup.
destruct(digit_input_lookup _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Local Abbreviation add_body:=(function_body guestFn_u256_addmod).
Theorem reached_addmod_word {F}(start en z:state 64 F) ws a rv:
mapped start ->reached Qz1e.entry_call start add_body en ->
FLOOKUP(globals en)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(add_body,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Bound Run;pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Visit:forall p u,reached add_body en p u ->reached Qz1e.entry_call start p u)by(intros;eapply reached_trans;eassumption).
assert(Workspace:forall p u,reached add_body en p u ->FLOOKUP(globals u)workspace_key=Some(ValWord ws)).
{ intros p u At;rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (proj1 Me) (eq_refl:keeps_key workspace_key post_workspace_function add_body=true) At));exact W. }
assert(Front:returning_cell_calls add_body en a product_writer).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look (function_body guestFn_u256_to_digits).
destruct(initialized_pack_operand start u ws (proj1 M) (Visit _ _ At) (Workspace _ _ At) ltac:(pose proof(w2n_lt a);lia))as(p & Ptr & Fit).
apply(fixed_stores_sound _ _ _ digit_offsets u t p a (Some(panSem.Return v)) Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look (function_body guestFn_trap_with);exact(f_equal(fun mem=>mem a)(trap_memory u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look (function_body guestFn_digits_divmod).
destruct(global_division_count start u (proj1 M)(Visit _ _ At))as(buf & len & U & _).
destruct(initialized_digit_operands start u (proj1 M)(Visit _ _ At))as(m & L & Cap & N).
exact(packed_product_preserves_word u t ws buf m a v (path_mapped _ _ _ _ Me At) (Workspace _ _ At) U L N Cap Bound Body). }
refine(checked_normal_effect_body _ en a (proj1 Me) loop_control add_store
(returning_tree product_writer 12)(returning_tree_sound _ _ en a (proj1 Me) Front 12)(loop_control_cell _ en a)
_ _ add_body_checked _ _ _ (reached_root _ _) Run Logic.I).
intros de dv Check u t r At E Good.
apply orb_true_iff in Check as[One|Zero].
- pose proof(reached_selected _ _ _ _ _ (proj1 M) (Visit _ _ At) One)as In;rewrite(high_add_sites true)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite <-Eq in E,Full;exact(add_high_word true start u t ws a r (proj1 M) Full Wu Bound E).
- pose proof(reached_selected _ _ _ _ _ (proj1 M) (Visit _ _ At) Zero)as In;rewrite(high_add_sites false)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite <-Eq in E,Full;exact(add_high_word false start u t ws a r (proj1 M) Full Wu Bound E).
Qed.
End Qz1ab8.

Module Qz1ab9.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz49 Qz165e.
Import Qz1ab8.
Import Qz1aa0.
Definition addmod_boundary f:=stack_effect f || bool_decide(f=strlit "u256_addmod").
Definition addmod_dispatch_check op:=opcode_effect_check addmod_boundary 5 op.
Section AddmodDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma addmod_writer site f args:addmod_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Fn:FLOOKUP guest_table(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(function_body guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(At:reached frame_dispatch_call s (function_body guestFn_u256_addmod)en)by(eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]).
assert(We:FLOOKUP(globals en)workspace_key=Some(ValWord ws))by(rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ (path_code _ _ (proj1 M) _ _ Root) (eq_refl:keeps_key workspace_key post_workspace_function frame_dispatch_call=true) At));exact Ws).
assert(Gl:globals z=globals en)by(apply fmap_eq_flookup;intro key;exact(full_globals_sound key _ (preserves_key_sound key 8)(function_body guestFn_u256_addmod) ltac:(vm_compute;reflexivity) en z o C Run)).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(linked_below_block_frame en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[|exact(linked_frame_transfer x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)].
intros addr Above;destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- exact(reached_addmod_word start en z ws addr ret M (reached_trans _ _ _ _ _ _ Root At) We ltac:(lia) Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14) (function_body guestFn_u256_addmod) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
Theorem addmod_dispatch_frame (t:state 64 F) op:
addmod_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(linked_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold addmod_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=dispatch_entry s op)in *;assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op (proj1 Ms)(reached_root _ _) Fetch Run)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(checked_effects_sound frame_dispatch_call s P Transport _ (checked_function_invocation _ _ P Transport addmod_boundary addmod_writer Ms 5) Ms leaf Check en r z At _ Body _).
- exact(linked_frame_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.

End AddmodDispatch.
Example addmod_byte_checked:addmod_dispatch_check(n2w 8)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1ab9.

Module Qz1aba.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Definition after_addmod_bytes:=without_byte after_blob_bytes 8.
End Qz1aba.

Module Qz1abb.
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
Import Qz5f7 Qz6f8 Qz8ad Qz173 Qz38a.
Import Qzf98.
Definition expansion_entry_observer(p:prog 64):=match p with Seq(If(Cmp _ (Var Local x)(panLang.Const _)) _ _) _=>bool_decide(x=strlit "expand_by")|_=>false end.
Example expansion_external:forallb(excluded_entry expansion_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_after_entry:forallb(excluded_entry expansion_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem expansion_entry_arenas {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start expand_body u ->guest_arenas u.
Proof.
intros M B Saved Site;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Saved)) as(Standalone & Pairs).
refine(paired_source_arena expansion_entry_observer start u expand_body 0 expansion_external expansion_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1abb.

Module Qz1abc.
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
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qz35 Qz40 Qzd4.
Import Qz324 Qzef Qz173.
Import Qz325 Qz8c.
Import Qz318.
Import Qz1abb Qzfa9 Qzfa2 Qzf98 Qz2c8 Qz1e.
Definition other_expansion_call f:=negb(bool_decide(f=strlit "extend_memory")).
Definition outside_expansion:=excludes_site expansion_entry_observer other_expansion_call.
Definition expansion_owner d:=member_name cm_roots(fst d) ||excluded_entry expansion_entry_observer other_expansion_call d.
Example expansion_owners_checked:forallb expansion_owner(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition priced_expansion_body b:=exists f ps sh,List.In f cm_roots /\FLOOKUP guest_table f=Some(ps,(b,sh)).
Lemma expansion_table_safe (fs:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps b sh:
forallb expansion_owner fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->
member_name cm_roots f=false ->other_expansion_call f=true ->outside_expansion b=true.
Proof.
intros Checked D Root Allowed;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checked;specialize(Checked _ V).
unfold expansion_owner,excluded_entry in Checked;cbn[fst snd]in Checked;rewrite Root,Allowed in Checked;exact Checked.
Qed.
Local Opaque guestAst.
Lemma expansion_owner_entry {F}(s:state 64 F) f args b ls rt:
code s=guest_table ->Qz81.entry_call s f args b ls rt ->other_expansion_call f=true ->
outside_expansion b=true \/priced_expansion_body b.
Proof.
intros C(vs & _ & L & _) Allowed;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as -> _ _|discriminate L].
destruct(member_name cm_roots f)eqn:Root;[right;exists f,ps,sh;split;[now apply member_name_in|exact D]|left].
exact(expansion_table_safe (functions guestAst) f ps b sh expansion_owners_checked D Root Allowed).
Qed.
Lemma outside_expansion_step {F} p(s:state 64 F)q u:code s=guest_table ->child_run p s q u ->
outside_expansion p=true ->outside_expansion q=true \/priced_expansion_body q.
Proof.
intros C Edge;destruct Edge;unfold outside_expansion;cbn[excludes_site];intros Q;apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(expansion_owner_entry _ _ _ _ _ _ C H);destruct kind as[[dst [hd|]]|];try exact Q;destruct hd as[k [sh z]];apply andb_true_iff in Q;tauto.
- apply(expansion_owner_entry _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem initialized_expansion_request {F}(start u:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start expand_body u ->bounded_request u.
Proof.
intros C Hit.
assert(Paths:forall p s,reached Qz1e.entry_call start p s ->
outside_expansion p=true \/exists body en,priced_expansion_body body /\reached Qz1e.entry_call start body en /\reached body en p s).
{ intros p s Site;induction Site as[|p s q t Site [Outside|(b & en & Price & At & Path)] Edge];[left;reflexivity| |].
- destruct(outside_expansion_step _ _ _ _ (path_code _ _ C _ _ Site) Edge Outside)as[H|H];[now left|right;exists q,t;split;[exact H|split;[eapply reached_child;eassumption|apply reached_root]]].
- right;exists b,en;split;[exact Price|split;[exact At|eapply reached_child;eassumption]]. }
destruct(Paths _ _ Hit)as[Bad|(b & en & (f & ps & sh & In & Fn) & At & Path)];[discriminate Bad|].
exact(cm_request_bound f ps b sh en u In Fn (path_code _ _ C _ _ At) Path).
Qed.
End Qz1abc.

Module Qz1abd.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz49 Qz165e.
Import asm.
Import Qz1ab4.
Lemma zero_expansion_frame {F}(s t:state 64 F)r:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Definition memory_boundary f:=trap_boundary f || bool_decide(f=strlit "extend_memory").


Section MemoryDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Variables a b:Qzc08.table_instance.
Let P:=fun x:state 64 F=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Grow:forall u z r,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->evaluate(function_body guestFn_extend_memory,u)=(r,z) ->finish_or_error r ->P z.





End MemoryDispatch.
End Qz1abd.

Module Qz1abe.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz49 Qz165e.
Import asm.
Import Qz1ab4.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.

Import Qz1abd Qz127b Qz63 Qz2c0 Qz6f5 Qz1ab4 Qz165e Qz1aa2 Qz476 Qz133c.


Section GrowingDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->
guest_arenas u /\Qz2c0.child_arena u rec /\placed_frame_buffer u ev /\
exists amount,has_word u(strlit "expand_by")amount /\w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64.





End GrowingDispatch.
End Qz1abe.

Module Qz1abf.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Definition after_mload_bytes:=without_byte after_addmod_bytes 81.
End Qz1abf.

Module Qz1ac0.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qz4f5 Qz55 Qz56 Qz60c Qz479 Qz478 Qz477 Qz473 Qze50 Qzdf7 Qz31e Qz2ac Qze1.
Import Qze68.
Definition checked_extra_effects special allow:=invariant_check (fun p=>special p || arithmetic_read_only(arithmetic_reader 5)p)(writes_or_reads allow).
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Variable special:prog 64->bool.
Hypothesis special_sound:forall p,special p=true ->preserves_phrase root start P p.
Lemma checked_extra_effects_sound p:checked_extra_effects special allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Special|Pass].
+ destruct(Run q x r t At E)as(D & B);exists t;refine(conj _ (conj D(conj B eq_refl))).
apply(special_sound q Special x r t At);[apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]|exact E|exact Flow].
+ apply(Same x t);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Pass x t r (path_code _ _ (proj1 mapped_start) _ _ At) E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End Qz1ac0.

Module Qz1ac1.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qzf98 Qz8c Qz4a Qz61c Qz620 Qz318 Qz2c8 Qz8b0 Qz31e Qzf26 Qzf21 Qze6f Qz4b7 Qz6f5.
Definition output_body(revert:bool):=function_body(if revert then guestFn_op_revert else guestFn_op_return).
Definition output_slot (a:exp 64):=match a with Op asm.Add [Var Global k;panLang.Const w]=>bool_decide(k=strlit "ev")&&
(bool_decide(w=n2w 104)||bool_decide(w=n2w 120)||bool_decide(w=n2w 128))|_=>false end.
Definition output_mark(p:prog 64):=match p with Store a _=>output_slot a|_=>false end.
Definition output_helpers:=Eval vm_compute in grow_preparation 12 (source_callees(output_body false)++source_callees(output_body true)).
Definition output_member:=member_name output_helpers.
Example output_helpers_closed:forallb(excluded_entry output_mark output_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_scalar_scope revert:scalar_store_scope output_mark output_member FEMPTY(output_body revert)=true.
Proof. destruct revert;vm_compute;reflexivity. Qed.
Lemma output_slot_address a:output_slot a=true ->exists i,(i=104 \/i=120 \/i=128) /\a=gas_addr(strlit "ev")i.
Proof.
intro Q;unfold output_slot in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K;subst.
apply orb_true_iff in W as[W|W];[apply orb_true_iff in W as[W|W]|];apply bool_decide_spec in W;subst;[exists 104|exists 120|exists 128];split;[tauto|reflexivity|tauto|reflexivity|tauto|reflexivity].
Qed.
End Qz1ac1.

Module Qz1ac2.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf26 Qz1aa1 Qz624 Qz476 Qz165f Qz133c Qzf28.
Import Qz1aa2 Qz49 Qz165e.
Import asm.
Import Qz1ab4.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf21 Qzf27 Qzf26 Qze93.

Import Qz1abd Qz127b Qz63 Qz2c0 Qz6f5 Qz1ab4 Qz165e Qz1aa2 Qz476 Qz133c.
Import Qz1abe Qz1ac0 Qz1ac1.
Definition output_name(rev:bool):=if rev then strlit "op_revert" else strlit "op_return".
Definition output_byte(rev:bool):N:=if rev then 253 else 243.
Definition output_callee rev f:=bool_decide(f=output_name rev).
Example output_code rev:FLOOKUP guest_table(output_name rev)=Some([],(output_body rev,One)).
Proof. destruct rev;vm_compute;reflexivity. Qed.




Section OutputDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qz8b7.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached Qz1e.entry_call start frame_dispatch_call s.
Hypothesis Fr:frame_record ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached frame_dispatch_call s (function_body guestFn_extend_memory) u ->
~has_word u(strlit "expand_by")(n2w 0) ->P u ->
guest_arenas u /\Qz2c0.child_arena u rec /\placed_frame_buffer u ev /\
exists amount,has_word u(strlit "expand_by")amount /\w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64.
Section HandlerCalls.
Hypothesis HandlerCalls:forall st g argv,memory_boundary g=true ->calls_here st g argv ->preserves_invocation frame_dispatch_call s P st g argv.




End HandlerCalls.




End OutputDispatch.
End Qz1ac2.

Module Qz1ac3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Import Qz1abf Qz1ac2.
Definition expansion_layout_for (byte:N) {F}(start:state 64 F):=forall s u ev rec bs pl rows n bo arr tx log builder msg fence first a b scratch,
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w byte)) ->
reached frame_dispatch_call s expand_body u ->~has_word u(strlit "expand_by")(n2w 0) ->
linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord scratch) ->
placed_frame_buffer u ev /\w2n scratch<=w2n rec.








Local Opaque byte_startup_obligations expansion_layout_for after_mload_bytes.
End Qz1ac3.

Module Qz1ac4.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qz8b1 Qz3bc Qz76 Qz2e1 Qz2ef Qzddd.
Import Qzf99 Qzf26 Qzf21 Qze6f.
Theorem linked_expansion_memory {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
frame_record ev ->guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr (h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _) Keys D Byte (Heap & High) ((Ev & Cur & Empty & Stack) & G).
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split.
- split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+ intros k In;apply Keys;cbn in In|-*;tauto.
+ intros off I;apply Field;cbn;intuition congruence.
Qed.
End Qz1ac4.

Module Qz1ac5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Local Opaque evaluate.
Import Qzf9c Qzf99 Qz1ac4 Qz8b1 Qz4a.
Lemma clear_tail_memory {F}(s t:state 64 F) dst len base size newlen rv ev:
mapped s ->frame_record ev ->active_child s ev ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->has_word s(strlit "nlen")newlen ->
evaluate(expansion_tail dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(returning_sequence (dynamic_clear dst len) _ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(dynamic_clear_range s u dst len base size (proj1 M) D N ltac:(change(size+32<18446744073709551616);lia) ltac:(pose proof(w2n_lt ev);lia) Clear)as(Loc & G & W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(has_word u(strlit "nlen")newlen);unfold has_word in *;now rewrite Loc).
assert(Eu:active_child u ev)by(unfold active_child;now rewrite G).
destruct(stored_word u v _ _ _ _ (gas_address_eval u _ ev 32 Eu) V Store)as(_ & _ & Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem within_expansion_memory {F}(s t:state 64 F) ev
(base len cap size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(clear_tail_memory entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev M Fr Ev A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New B3)as Pu.
exact Pu.
Qed.
End Qz1ac5.

Module Qz1ac6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Local Opaque evaluate.
Import Qz12f1 Qzf9c Qz1c Qz3bc Qze67 Qze8d Qzf9a.
Import Qz12f4 Qz12f7 Qz1ac5 Qz8b1 Qz4a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Import Qz12f1 Qzf9c Qz1c Qz3bc Qze67 Qz4a Qze8d Qzf9a.
Import Qz12f4 Qz40.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Import Qzf9c Qz12f7 Qz8b1.
Lemma reserve_and_clear_memory {F}(s t:state 64 F) ev
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
expansion_memory s t ev /\active_child t ev /\locals t=locals s /\gas_cell t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:guest_arenas t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold arena_pointers;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold active_child;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply scratch_frame_slot_disjoint;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold gas_cell;rewrite High;[exact Base|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qz68.offset_equal ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem growth_arm_memory {F}(s t:state 64 F) ev
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
expansion_memory s t ev /\active_child t ev /\gas_cell t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->has_word s k w ->has_word t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:guest_arenas after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_and_clear_memory after u ev fp sp base cap nc
Ma Fr ltac:(unfold active_child;rewrite Gl;exact Active) Aa ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest)as(Pu & ActiveU & Lu & Bu & Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in *;rewrite <-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply leave_word;[congruence|unfold has_word;rewrite Lu;apply Keep;assumption].
Qed.
Theorem growing_expansion_memory {F}(s t:state 64 F) ev
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(growth_arm_memory entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as(Pm & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ ActiveM (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(clear_tail_memory mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev Mm Fr ActiveM A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo & Hi),Pu as(Lo' & Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End Qz1ac6.

Module Qz1ac7.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf98.
Import Qzf9c.

Import Qzfa2.

Import Qz1abd Qzf45 Qz127b Qzf6f.
Import Qzf99 Qzf9a Qz1ac4 Qz1ac5 Qz1ac6.
Theorem buffered_expansion_frames {F}(v out:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first a b amount val:
mapped v ->frame_record ev ->guest_arenas v ->
placed_frame_buffer v ev ->has_word v(strlit "expand_by")amount ->
w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64 ->
linked_frame_state v ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(expand_body,v)=(Some(panSem.Return val),out) ->
linked_frame_state out ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Mv Ev Arena (fp & Fp & Floor & Length & Cap) Sz Safe (Stack & Driver) Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- exact(linked_frame_transfer v out ev rec bs pl rows n bo arr tx log builder msg fence first a b (zero_expansion_frame v out _ Sz Expand) (conj Stack Driver)).
- pose proof Stack as(Active & _ & _ & _ & _ & _ & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
apply(linked_expansion_memory v out ev rec bs pl rows n bo arr tx log builder msg fence first a b Ev (expansion_arenas v out val Mv Arena Expand)).
+ intros key Key;exact(expansion_export v out key val Key (proj1 Mv) Expand).
+ exact(proj1(evaluate_invariants _ _ _ _ Expand)).
+ exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Expand)))).
+ set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
* exact(within_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia) Expand).
* exact(growing_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand).
+ exact(conj Stack Driver).
Qed.
End Qz1ac7.

Module Qz1ac8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Import Qz12f1 Qz1c Qz3bc Qze67 Qz4a Qze8d Qzf9a.
Import Qz12f3 Qz4f.
Import Qz12f4 Qz40.

Import Qz6f5 Qzd4.
Import Qzf9c Qz12f7.
Import Qz12f6 Qz127b.
Import Qz12f5 Qz12f8 Qz12f9 Qz12fa Qz8b1 Qz1ac6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma reserve_buffer_capacity {F}(s t:state 64 F) ev
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
reserved_capacity t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(reserve_and_clear_memory s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_ & _ & _ & Bt & _).
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(reserve_frame_end s u _ fp sp (nc-cap)%w (proj1 M) SP Fp Sp Ord (eval_capacity_delta s cap nc Cap New) Alloc)as(Gp & FitQ).
exists nc,(heap_next fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.

Theorem chosen_buffer_capacity {F}(s t:state 64 F) ev
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
reserved_capacity t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
assert(Aa:guest_arenas after)by(unfold after,choice_state;destruct(_ <? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_buffer_capacity after u ev fp sp base cap nc
Ma Fr ltac:(unfold active_child;rewrite Gl;exact Ev0) Aa ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest)as(c & f & Bc & Cc & PtrFinal & Low & Le & Fits).
exists c,f;repeat split;try assumption;lia.
Qed.

Theorem within_buffer_placement {F}(s t:state 64 F) ev
(base len cap size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }

assert(R:reserved_capacity entry ev (n2w base) (n2w(len+size))).
{ destruct Buf as(f & Fp & _ & _ & EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold load_table in EndCap;unfold gas_cell in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap |- * by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(placed_frame_buffer u3 ev);exact(expansion_tail_buffer entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w base)(n2w(len+size)) rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New R B3).
Qed.

Theorem growing_buffer_placement {F}(s t:state 64 F) ev
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->guest_arenas s ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(growth_arm_memory entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as(_ & ActiveM & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ ActiveM (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(chosen_buffer_capacity entry mid ev fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch)as Reservation.
change(placed_frame_buffer u3 ev).
exact(expansion_tail_buffer mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w base) (n2w(len+size)) rv ev Mm Fr ActiveM A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Reservation Tail).
Qed.
End Qz1ac8.

Module Qz1ac9.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf98.
Import Qzf9c.

Import Qzfa2.

Import Qz1abd Qzf45 Qz127b Qzf6f.
Import Qzf99 Qzf9a Qz1ac4 Qz1ac5 Qz1ac6.
Import Qz12c1 Qze6f Qz1ac8 Qz1abb Qz1abc.
Theorem initialized_buffer_expansion input ctxt s0 k v out ev amount rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start expand_body v ->
frame_record ev ->active_child v ev ->placed_stack v ev ->placed_frame_buffer v ev ->
has_word v(strlit "expand_by")amount ->evaluate(expand_body,v)=(Some(panSem.Return rv),out) ->placed_frame_buffer out ev.
Proof.
intros D start Pairs Hit Ev Active Stack Buf Sz Expand.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Hit)as Mv.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(buffer_data_transfer v out ev);[|exact Buf].
pose proof(zero_expansion_frame v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof(expansion_entry_arenas start v M (declaration_base _ _ _ D) Pairs Hit)as Arena.
destruct(initialized_expansion_request start v (proj1 M) Hit)as(d & Arg & Small);unfold has_word in Arg;rewrite Sz in Arg;injection Arg as <-.
pose proof Buf as(fp & Fp & Floor & Length & Cap).
destruct Stack as(b & h & c & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(within_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia) Expand Buf).
+ exact(growing_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Buf).
Qed.
End Qz1ac9.

Module Qz1aca.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Import Qz1abf Qz1ac2.
Import HostMemory.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ac0 Qz49 Qz1ab4 Qz12d2 Qz12c1 Qz1ac9 Qz12d4 Qz1ac1.
Definition buffer_memory_boundary f:=stack_effect f || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").




Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached Qz1e.entry_call start frame_dispatch_call s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qz8b7.builder_region.
Variables a b:Qzc08.table_instance.
Hypothesis Fr:frame_record ev.
Let P:=fun (x:state 64 HostMemory.HostMemory)=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer x ev.
Lemma buffered_memory_same_data x y:memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof. intros E A B (L & Buf);split;[exact(linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E A B L)|exact(buffer_data_transfer x y ev E Buf)]. Qed.
Lemma buffered_stack_call site f args:stack_effect f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here x p ls rt o z Visit (Live & Buf) En Run Good.
split;[exact(arithmetic_stack_writer start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M At Fr site f args Check Here x p ls rt o z Visit Live En Run Good)|].
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M At) Visit)as Mx.
destruct(proj1 Live)as(Ex & _ & _ & St).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(slot_buffer x z f args p ls rt ev o Slot Mx Ex En Run Buf).
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Run Good Buf).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) En)as(-> & Width).
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Run Good Buf).
Qed.
Lemma buffered_memory_call site f args:buffer_memory_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s P site f args.
Proof.
intros Check Here;unfold buffer_memory_boundary in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Trap]|Grow];[exact(buffered_stack_call site f args Stack Here)| |].
- apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit Live En Run Good.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Visit))as C.
pose proof En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C trap_lookup Found)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
+ exact(trap_excludes_return _ _ _ Run).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 1) (function_body guestFn_trap_with) ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x)) z _ C Run).
- apply bool_decide_spec in Grow;subst f;intros x p ls rt o z Visit (Live & Buf) En Run Good.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ At Visit))as C.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ At Visit)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
+ pose proof(expansion_entry_arenas start u M (declaration_base _ _ _ D) Pairs Hit)as Arena.
destruct(initialized_expansion_request start u (proj1 M) Hit)as(amount & Arg & Small).
split.
* apply(buffered_expansion_frames u z ev rec bs pl rows n bo arr tx log builder msg fence first a b amount rv (path_mapped _ _ _ _ M Hit) Fr Arena Buf Arg);[|exact(linked_frame_transfer x u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)|exact Run].
destruct Arena as(h & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & Bound & _).
change(placed_frame_buffer u ev)in Buf;destruct Buf as(f & Fp' & Floor & Len & Cap);rewrite Fp in Fp';injection Fp' as <-.
change(w2n sp<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia.
* destruct(proj1 Live)as(Ex & _ & _ & St);exact(initialized_buffer_expansion input ctxt s0 k u z ev amount rv D Pairs Hit Fr Ex St Buf Arg Run).
+ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 4) expand_body ltac:(vm_compute;reflexivity) u z _ C Run).
Qed.
End Handler.
End Qz1aca.

Module Qz1acb.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qzf98 Qz8c Qz4a Qz61c Qz620 Qz318 Qz2c8 Qz8b0 Qz31e Qzf26 Qzf21 Qze6f Qz4b7 Qz6f5.
Import Qz12c1 Qz127b Qz1ac1.
Lemma output_slot_effect {F}(en s t:state 64 F)revert ev i rhs r:
mapped en ->frame_record ev ->active_child s ev ->(i=104 \/i=120 \/i=128) ->
reached(output_body revert)en(Store (gas_addr(strlit "ev")i) rhs)s ->
evaluate(Store (gas_addr(strlit "ev")i) rhs,s)=(r,t) ->
globals t=globals s /\forall x,outside_interval (w2n(ev+n2w i)%w) 8 x ->memory t x=memory s x.
Proof.
intros M Fr Ev Off At Run.
assert(Slot:output_slot(gas_addr(strlit "ev")i)=true)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Room:w2n ev+280<dimword 64)by(destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(I:i+8<=280)by intuition lia.
assert(Width:forall v,eval s rhs=Some v ->8*N.of_nat(List.length(flatten v))<=8).
{ intros v V;destruct(scoped_stores_scalar output_mark output_member output_helpers_closed (output_body revert) FEMPTY (output_scalar_scope revert) en s _ rhs (proj1 M)
ltac:(intros k sh Bad;discriminate Bad) At Slot v V)as(w & ->);cbn;lia. }
exact(bounded_store_effect _ _ s t r (ev+n2w i)%w 8 (gas_address_eval s _ ev i Ev) ltac:(rewrite frame_slot_offset by lia;lia) Width Run).
Qed.
End Qz1acb.

Module Qz1acc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Import Qz1abf Qz1ac2.
Import HostMemory.
Import Qz1ac3 Qz1ac7 Qz473 Qz479 Qz31e.
Import Qz477 Qz1aca Qz9d Qz12c1 Qze6f ProtectedGlobal Qzf21 Qz4f5 Qz50 Qz165e Qzf0 Qz73.
Import Qz1017 Qz17d Qz1018.
Theorem active_buffer_writes {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first a b start size:
frame_record ev ->w2n(load_table(memory s)ev 24)<=start -> start+size<=w2n(load_table(memory s)ev 24)+w2n(load_table(memory s)ev 32) ->
writes_in s t start size ->memaddrs t=memaddrs s ->be t=be s ->
linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->placed_frame_buffer s ev ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer t ev.
Proof.
intros Fr From To (G & W) D Byte (Stack & Driver) Buf.
pose proof Buf as(fp & Fp & Floor & Length & Cap).
pose proof Stack as(Ev & Cur & Empty & base & height & cap & other & sp & B & H & C & Rest).
destruct Rest as(Sz & CapS & Bot & Fit & Sp & Fp' & Floor' & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
set(mem:=load_table(memory s)ev 24)in *;set(len:=load_table(memory s)ev 32)in *.
assert(Field:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;apply W;right;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split|].
- split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,height,cap,fp,sp;rewrite !Field by lia;rewrite G;auto 12.
- apply(linked_driver_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Driver).
+ intros;now rewrite G.
+ exact D.
+ exact Byte.
+ intros x X;apply W;left;lia.
+ intros i I;apply Field;cbn in I;intuition lia.
- apply(buffer_fields_transfer s t ev);[now rewrite G|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
Qed.
End Qz1acc.

Module Qz1acd.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qz4f9 Qz61c Qz318 Qz415 Qz44a.
Import Qzfa1 Qzfa0 Qzf8a.
Import Qzfa2 Qzf9f.
Import alist.
Import Qze7e Qze7a Qze8e Qze79 Qze77 Qz81 Qz17a Qz4a Qze7d.
Import Qzfa3 Qze74 Qze80 Qz17b Qzfa5 Qzfa7 Qzfa6 Qzf3.
Import Qzfbf Qzfc0 Qzfb4 Qz190 Qz44a Qzea Qz4f5 Qz318 Qz17c Qze78 Qzfbb Qz149 Qz3d2 Qz8b1.
Import Qzfc1 Qz8b0 Qz2c8 Qzd3.
Definition wide_body:=function_body guestFn_op_mstore.
Definition wide_args:=[Var Local(strlit "value");Op asm.Add[frame_slot 24;Var Local(strlit "s")]]:list(exp 64).
Definition wide_store:=panLang.Call(Some(None,None))(strlit "u256_to_be32")wide_args.
Definition wide_mark(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32")|_=>false end.
Definition wide_helpers:=Eval vm_compute in grow_preparation 16(map strlit ["stack_pop";"charge_with_memory";"sat_word";"pc_add";"u256_to_be32"]).
Definition wide_member:=member_name wide_helpers.
Example wide_table:forallb(excluded_entry wide_mark wide_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example wide_callees:wide_member(strlit "stack_pop")=true /\wide_member(strlit "charge_with_memory")=true /\wide_member(strlit "sat_word")=true /\wide_member(strlit "pc_add")=true /\wide_member(strlit "u256_to_be32")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wide_no_callee {F}(s:state 64 F) f args body ls rt q u:code s=guest_table ->entry_call s f args body ls rt ->wide_member f=true ->
wide_mark q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(excluded_body wide_mark wide_member wide_table s f args body ls rt C E A)as X.
pose proof(excluded_reach wide_mark wide_member wide_table body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma wide_decall {F}(s:state 64 F) k sh f args q tg u:code s=guest_table ->wide_member f=true ->wide_mark tg=true ->
reached(DecCall k sh f args q)s tg u ->
exists val z body ls rt,entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(wide_no_callee _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma wide_seqcall {F}(s:state 64 F) f args q tg u:code s=guest_table ->wide_member f=true ->bool_decide(f=strlit "u256_to_be32")=false ->wide_mark tg=true ->
reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->
exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A N Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(reach_first _ _ _ _ More)as[(Eq & _)|(p' & st' & Step' & More')].
{ rewrite <-Eq in Mq;change(bool_decide(f=strlit "u256_to_be32")=true)in Mq;congruence. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(wide_no_callee _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Lemma wide_site_reached {F}(s t:state 64 F)tg:code s=guest_table ->wide_mark tg=true ->reached wide_store s tg t ->tg=wide_store /\t=s.
Proof.
intros C Mark R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(p & u & Edge & More)];[auto|].
unfold wide_store in Edge;inversion Edge;subst;exfalso;eapply wide_no_callee;[exact C|eassumption|vm_compute;reflexivity|exact Mark|exact More].
Qed.
End Qz1acd.

Module Qz1ace.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qz18 Qz4a Qzde Qz8b1 Qz63 Qz127b Qz5 Qz3 Qz4d Qz1 Qz12c1 Qz1ac8 Qzf98 Qzd4 Qzd7b Qz6f5 Qz55 Qz54 Qz18e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma zero_expansion_layout {F}(s t:state 64 F)r:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;reflexivity.
Qed.
Theorem bounded_expansion_buffer {F}(v out:state 64 F) ev amount rv fp sp:
mapped v ->frame_record ev ->active_child v ev ->guest_arenas v ->
FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->placed_frame_buffer v ev ->
has_word v(strlit "expand_by")amount ->w2n amount<274877906944 ->
evaluate(expand_body,v)=(Some(panSem.Return rv),out) ->placed_frame_buffer out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(buffer_data_transfer v out ev);[|exact Buf].
pose proof(zero_expansion_layout v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof Buf as(f & Fp' & Floor & Length & Cap);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
+ exact(within_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia) Expand Buf).
+ exact(growing_buffer_placement v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Buf).
Qed.
End Qz1ace.

Module Qz1acf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Import Qz12f1 Qz1c Qz3bc Qze67 Qz4a Qze8d Qzf9a.
Import Qz12f3 Qz4f.
Import Qz12f4 Qz40.

Import Qz6f5 Qzd4.
Import Qzf9c Qz12f7.
Import Qz12f6 Qz127b.
Import Qz12f5 Qz12f8 Qz12f9 Qz12fa Qz8b1 Qz1ac6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1ace Qz2ac Qz81 Qze3 Qz54 Qz2b5 Qz17c Qz42.
Lemma expansion_result_length {F}(s t:state 64 F)ev (len size:N) rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=Word(n2w len) ->
has_word s(strlit "expand_by")(n2w size) ->evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(zero_expansion_layout s t _ Size Run)as Eq.
change(gas_cell(state_frame t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.

destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Grow & Tail).
destruct(returning_sequence (dynamic_clear clear_address expand_quantity) _ _ _ _ eq_refl Tail)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store(gas_addr(strlit "ev")32)(Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
assert(Em:active_child mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(full_globals_sound (strlit "ev") _ (preserves_key_sound _ 5) (If expansion_cond growth_arm panLang.Skip) _ entry mid None (proj1 M) Grow);vm_compute;reflexivity. }
unfold active_child;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(mapped_preserved _ entry _ _ Grow M).
assert(Eu:active_child u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(full_globals_sound (strlit "ev") _ (preserves_key_sound _ 5) (dynamic_clear clear_address expand_quantity) _ mid u None (proj1 Mm) Clear);vm_compute;reflexivity. }
unfold active_child;rewrite K;exact Em. }
assert(Lm:has_word mid(strlit "nlen")(n2w(len+size))).
{ unfold has_word;rewrite(framed_sound (strlit "nlen") (If expansion_cond growth_arm panLang.Skip) eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:has_word u(strlit "nlen")(n2w(len+size))).
{ unfold has_word;rewrite(framed_sound (strlit "nlen") (dynamic_clear clear_address expand_quantity) eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(Qz50.stored_word u v _ (Var Local(strlit "nlen")) _ _ (gas_address_eval u _ ev 32 Eu) Lu Store)as(_ & Val & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-.
all: exact Val.
Qed.
End Qz1acf.

Module Qz1ad0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfaa.
Import Qzfab.
(* Coverage postcondition of extend_memory_cost1 and charge_with_memory. *)
Lemma ceil32_bounds {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>gas_ceiling_word ->w2n x<=w2n z /\w2n z mod 32=0 /\(w2n x mod 32=0 ->z=x).
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[exact Z|reflexivity]].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(nonsaturated_add_extent en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w & Eq & Exact)end.
injection Eq as <-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod (w2n x) 32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End Qz1ad0.

Module Qz1ad1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfaa.
Import Qzfab.
Import Qz1ad0.
Lemma ceil32_small_upper {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
w2n x<=68719476736 -> w2n z<=w2n x+32.
Proof.
intros C X Run Small;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
lia.
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(add_sat_no_overflow en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End Qz1ad1.

Module Qz1ad2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfaa Qzfb6.
Import Qzfb7 Qzfb8.
Lemma small_memory_price_finite {F}(s t:state 64 F) x v:
code s=guest_table ->has_word s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord gas_ceiling_word.
Proof.
intros C X Al Small Run ->.
destruct(nonsaturated_memory_price s t x gas_ceiling_word C X Run (or_intror(conj Al Small)))
as(n & _ & Price & N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(memory_words_monotone _ _ B)as Cap.
change(memory_price_words 4294967295)with 36028809887088637 in Cap.
change(w2n gas_ceiling_word)with 18446744073709551615 in Price;lia.
Qed.
Lemma small_rounded_coverage {F}(s t:state 64 F) before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
w2n after mod 32=0 ->w2n after/32<4294967296 ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(memory_cost_binding _ _ _ _ _ _ _ C A Tail)as(post & sz & cv & u & zz & Cpost & Apost & After & Cu & Lu & More).
assert(Bu:has_word u(strlit "before")before)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(memory_cost_binding _ _ _ _ _ _ _ Cu Bu More)as(pre & pz & bv & v & endp & Cpre & Bpre & Before & Cv & Lv & Guard).
pose proof(small_memory_price_finite post sz after cv Cpost Apost Al Small After)as Fin.
destruct(guarded_returns _ _ _ (panLang.Return _) _ _ eq_refl Guard)as(w & Test & Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=gas_ceiling_word)=false)by(destruct(bool_decide(ca=gas_ceiling_word))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=gas_ceiling_word)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as <-.
cbn iota in Branch.
apply returned_expression in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold has_word in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _ <-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qz1ad2.

Module Qz1ad3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfaa.
Import Qzfb2 Qz1ad1 Qz1ad2 Qz1ad0.
Lemma bound_small_ceil {F}(s t:state 64 F) key x name q rv:
w2n x<=68719476736 -> code s=guest_table ->has_word s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z (u last:state 64 F),code u=guest_table /\locals u=locals s |+ (key,ValWord z) /\w2n x<=w2n z /\
(w2n z mod 32=0 /\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(ceil32_lower en mid x out C eq_refl Body)as(z & -> & Le);
pose proof(ceil32_small_upper en mid x z C eq_refl Body Small)as Upper;
assert(Fin:z<>gas_ceiling_word)by(intro H;rewrite H in Upper;change(w2n gas_ceiling_word)with 18446744073709551615 in Upper;lia);
destruct(ceil32_bounds en mid x z C eq_refl Body Fin)as(_ & Al & _)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem small_quoted_endpoint_extent {F}(s t:state 64 F)cur endpoint fee delta:
code s=guest_table ->has_word s(strlit "cur")cur ->has_word s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(rounding_calls,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(bound_ceil_local _ _ _ _ _ _ _ C Cur Run)as(before & u & last & Cu & Lu & _ & Same & Tail);specialize(Same Al);subst before.
assert(E:has_word u(strlit "endp")endpoint)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(bound_small_ceil _ _ _ _ _ _ _ Small Cu E Tail)as(after & v & z & Cv & Lv & Le & (Aligned & Upper) & Decision).
assert(B:has_word v(strlit "before")cur)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:has_word v(strlit "after")after)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(small_rounded_coverage v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End Qz1ad3.

Module Qz1ad4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qz1ad3.
Theorem small_priced_range_fits {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(add_sat_no_overflow entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in *.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n gas_ceiling_word)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(small_quoted_endpoint_extent v z cur endpoint fee delta (proj1 Mu) Cv Ev' Al More ltac:(lia));lia.
Qed.

Import Qzfb5 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Theorem small_single_range_fits {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736 ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(small_priced_range_fits w final ev cur _ _ fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1ad4.

Module Qz1ad5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qzfb5 Qzfad Qz4f5.
Import Qzfbf Qz1ad4 Qzfba.
Lemma bounded_or_payable_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
w2n dl<137438953472 /\w2n dl mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
(f<>gas_ceiling_word \/ w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736) ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & dl & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A [Fin|Small].
- eapply(single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(small_single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End Qz1ad5.

Module Qz1ad6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qzfb5 Qzfad Qz4f5.
Import Qzfbf Qz1acf Qzfbd Qzfbe Qzfbb Qzfbc Qz18e Qz8c Qzfab Qza1 Qze77 Qz149 Qz3d2 Qzd3 Qzf98 Qz4a.
Local Opaque guest_table evaluate.
Import Qz1ad5.
Theorem bounded_or_existing_charge_covers {F}(s t:state 64 F) rv ev(cur gas base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 32=panSem.Word cur ->gas_cell s ev 64=panSem.Word gas ->
(w2n gas<18446744073709551615 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur \/ w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=68719476736) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
saturated_operand h i j k=n2w 0 \/
exists len,gas_cell t ev 32=panSem.Word len /\w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n len /\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bounded_or_payable_quote s t _ rv a b c d h i j k M Sa Sz Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Bd & Ald & Cov).
specialize(Cov ev cur Fr Ev M32 Al).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
(* total := add_sat(base, x.0) *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:has_word aen(strlit "a")base)by(unfold aen,has_word;cbn;reflexivity).
assert(Hb:has_word aen(strlit "b")f)by(unfold aen,has_word;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
(* charge_gas(total) *)
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(call_then_return _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord gas_ceiling_word))as[->|NE];[eexists;reflexivity|].
destruct(nonsaturated_add_extent aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=guest_table)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ add_read_only aen z _ ltac:(exact(proj1 Mm)) Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(mapped_preserved _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64 Mgn Fr ltac:(lia) eq_refl)|unfold gas_cell;transitivity(memory s(ev+n2w 64)%w);[rewrite <-Mgen;reflexivity|exact M64]]. }
destruct(charge_gas_debit gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after & _ & Debit).
assert(Span:saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z base gas_ceiling_word(ValWord tot)Ha Hb Add NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
(* extend_memory(x.1) *)
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite <-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(mapped_preserved _ gen z2 _ Cr2 (mapped_preserved _ aen z _ Add Mm)).
assert(Active:active_child een ev)by(unfold active_child;now rewrite Ge).
assert(L:gas_cell een ev 32=Word(n2w(w2n cur)))by(unfold gas_cell;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:has_word een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,has_word;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev (w2n cur) (w2n dl) v3 Me Fr Active L SzE Cr3)as L32.
rewrite <-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(ret_state _ _ _ _ Tail4)as(Mt & _).
exists(cur+dl)%w;split;[unfold gas_cell;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.












(* The first pop of both store instructions supplies the byte offset. *)
Definition first_store_offset_fits {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=
forall z a b c d,
evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=
(Some(panSem.Return(call_value a b c d)),z) ->
w2n(saturated_operand a b c d)+width<=w2n cur.
End Qz1ad6.

Module Qz1ad7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb5 Qzfb4 Qzea Qzdb Qze9.
Lemma overflow_pricing {F}(s t:state 64 F) off size rv:
mapped s ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
dimword 64<=w2n off+w2n size ->evaluate(endpoint_pricing,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)].
Proof.
intros M Off Size Over Run.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(sat_lower entry mid off out eq_refl Body)as(endpoint & -> & Min).
assert(Max:endpoint=gas_ceiling_word).
{ destruct(decide(endpoint=gas_ceiling_word))as[Yes|No];[exact Yes|].
destruct(nonsaturated_add_extent entry mid off size (ValWord endpoint)eq_refl eq_refl Body ltac:(intro H;injection H as H;contradiction))as(w & Eq & Sum).
pose proof(w2n_lt w);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
assert(Test:bool_decide(endpoint=gas_ceiling_word)=true)by(now apply bool_decide_spec).
rewrite Test in G;pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early.
change(Some(panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])=Some rv)in Early;now injection Early.
Qed.
Local Opaque endpoint_pricing.
Lemma overflow_single_quote {F}(s t:state 64 F)a b c d h i j k rv:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
dimword 64<=w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)].
Proof.
intros M Start Size Over E;destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;change(w2n(saturated_operand(n2w 0)(n2w 0)(n2w 0)(n2w 0)))with 0 in Over;pose proof(w2n_lt(saturated_operand a b c d));lia. }
unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
apply(overflow_pricing w final (saturated_operand a b c d)(saturated_operand h i j k) rv Mw);try assumption.
- unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
- unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1ad7.

Module Qz1ad8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz16 Qz24 Qz40.
Import Qz41 Qz38.

Import string.
Import mlstring.
Import Qz5 Qz3 Qz0.
Import Ast.

Import Qz13 Qz7 Qz8 Qza Qz9 Qz25 Qzb.
Import Qz42 Qz43 Qz19.
Import Qz44 Qz1c Qz40.
Import Qzc0 Qz4d.
Import Qzc1.
Import backend_common.
Import Qzf9d Qzd0 Qz67 Qz150.
Import Qzf9e Qz415.
Import Qzf9f Qz3c5.
Local Opaque guest_table evaluate.
Import Qzfab Qzfb2 Qzfaa Qz55 Qzd4 Qz8b1 Qzde Qz149 Qz3d2 Qz50 Qzd3.
Import Qzfb3 Qzfb4 Qzea Qzdb Qze9.
Local Opaque endpoint_pricing.
Import Qzfb5 Qzfad.
Import Qza1 Qz8f Qz9c Qz18e Qz54 Qz4f5 Qz55 Qz1ad7 Qzfbf Qzf89 Qzfbc.
Lemma bound_overflow_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
dimword 64<=w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
f=gas_ceiling_word /\dl=n2w 0.
Proof.
intros M Sa Sz Over Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(V:val=panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])by(exact(overflow_single_quote entry z a b c d h i j k val M eq_refl eq_refl Over Body));subst val.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists gas_ceiling_word,(n2w 0),mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;reflexivity]]]]]].
Qed.
Theorem overflow_charge_frame {F}(s t:state 64 F) ev base a b c d h i j k rv:
mapped s ->active_child s ev ->has_word s(strlit "base")base ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
dimword 64<=w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall addr,addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr.
Proof.
intros M Ev Bs Sa Sz Over Run;unfold function_body in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(bound_overflow_quote s t _ rv a b c d h i j k M Sa Sz Over Run)as(f & dl & mid & last & Mm & MG & Lmid & Tail & Mtl & Gtl & Max & ->).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
(* total := add_sat(base, x.0) *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & val & z & u & Args & Look & Add & Tail2 & Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as <-.
assert(FnA:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:has_word aen(strlit "a")base)by(unfold aen,has_word;cbn;reflexivity).
assert(Hb:has_word aen(strlit "b")f)by(unfold aen,has_word;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
(* charge_gas(total) *)
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(call_then_return _ _ _ _ _ _ Tail2)as(vs2 & pc2 & ls2 & sh2 & v2 & z2 & Ar2 & Lr2 & Cr2 & Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord gas_ceiling_word))as[->|NE];[eexists;reflexivity|].
destruct(nonsaturated_add_extent aen z base f val Ha Hb Add NE)as(sum & -> & _);eexists;reflexivity. }
destruct Vw as(tot & ->);injection Ar2 as <-.
assert(FnG:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=guest_table)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_ && _)%bool in Lr2;[injection Lr2 as <- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ add_read_only aen z _ ltac:(exact(proj1 Mm)) Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(charge_gas_frame gen z2 ev v2 EvG Cr2)as(Gz2 & Mz2).
(* extend_memory(x.1) *)
destruct(call_then_return _ _ _ _ _ _ Tail3)as(vs3 & pc3 & ls3 & sh3 & v3 & z3 & Ar3 & Lr3 & Cr3 & Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as <-.
assert(FnE:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_ && _)%bool in Lr3;[injection Lr3 as <- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
assert(Zero:has_word een(strlit "expand_by")(n2w 0))by reflexivity.
pose proof(empty_expansion_returns een z3 v3 Zero Cr3)as Frame.
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
split.
- rewrite Gtl,Elast;change(globals u=globals s);rewrite Gt;change(globals z3=globals s);rewrite(f_equal(@globals 64 F)Frame:globals z3=globals z2),Gz2;exact Ggen.
- intros addr A B;rewrite Mtl,Elast;change(memory u addr=memory s addr);rewrite Mt;change(memory z3 addr=memory s addr);rewrite(f_equal(@memory 64 F)Frame:memory z3=memory z2),Mz2 by assumption;now rewrite <-Mgen.
Qed.
End Qz1ad8.

Module Qz1ad9.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qz4f9 Qz61c Qz318 Qz415 Qz44a.
Import Qzfa1 Qzfa0 Qzf8a.
Import Qzfa2 Qzf9f.
Import alist.
Import Qze7e Qze7a Qze8e Qze79 Qze77 Qz81 Qz17a Qz4a Qze7d.
Import Qzfa3 Qze74 Qze80 Qz17b Qzfa5 Qzfa7 Qzfa6 Qzf3.
Import Qzfbf Qzfc0 Qzfb4 Qz190 Qz44a Qzea Qz4f5 Qz318 Qz17c Qze78 Qzfbb Qz149 Qz3d2 Qz8b1.
Import Qz150 Qz120 Qzdb Qzfc1 Qz1ad6.
Import Qz1acd.
Definition wide_t1:=match wide_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition wide_t2:=match wide_t1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition wide_t3:=match wide_t2 with Seq _ q=>q|_=>panLang.Skip end.
Definition wide_cwm:=match wide_t2 with Seq c _=>c|_=>panLang.Skip end.
Definition wide_t4:=match wide_t3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition wide_t5:=match wide_t4 with Seq _ b=>b|_=>panLang.Skip end.
Example wide_shape:
wide_body=DecCall(strlit "start")quad(strlit "stack_pop")[]wide_t1 /\
wide_t1=DecCall(strlit "value")quad(strlit "stack_pop")[]wide_t2 /\
wide_t2=Seq wide_cwm wide_t3 /\
wide_cwm=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 32);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
wide_t3=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]wide_t4 /\
wide_t4=Seq wide_store wide_t5 /\
wide_t5=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1771.
Local Opaque evaluate guest_table guestAst.
Import Qz1ad8 Qz6f5.
Theorem classified_wide_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+32<=w2n cur \/ (w2n(saturated_operand a b c d)+32<=dimword 64+w2n(load_table(memory e)ev 40) /\ P(saturated_operand a b c d)))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached wide_body e tg u ->wide_mark tg=true ->
tg=wide_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset+32<=w2n len \/ (heapEnd<=w2n offset /\ w2n offset+32<=dimword 64+w2n(load_table(memory u)ev 40) /\P offset)).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(gas_cell e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct wide_shape as(B0 & B1 & B2 & Bc & B3 & B4 & B5).
destruct wide_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,quad_shape)))by(vm_compute;reflexivity).
(* first stack_pop *)
rewrite B0 in R.
destruct(wide_decall e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(stack_pop_frame(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(frame_slot_read _ ev 16 sp0 Ev(scalar_frame_access _ ev 16 M1 Fr ltac:(lia) eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(mapped_preserved _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia) N)). }
(* second stack_pop *)
rewrite B1 in R1.
assert(C1:code e1=guest_table)by exact(proj1 Me1).
destruct(wide_decall e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(stack_pop_frame(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(frame_slot_read _ ev 16 _ Ev1(scalar_frame_access _ ev 16 M2 Fr ltac:(lia) eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(mapped_preserved _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia) N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
(* charge_with_memory(3, start, <1,0,0,0>) *)
rewrite B2,Bc in R2.
assert(C2:code e2=guest_table)by exact(proj1 Me2).
destruct(wide_seqcall e2 _ _ _ _ u C2 Mc eq_refl Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(shape_is_quad v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(call_value a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(call_value(n2w 32)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:active_child en ev)by(unfold active_child;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->gas_cell en ev o=gas_cell e ev o).
{ intros o Ho N;unfold gas_cell;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
w2n(saturated_operand a1 b1' c1 d1)+32<=w2n cur \/ (w2n(saturated_operand a1 b1' c1 d1)+32<=dimword 64+w2n(load_table(memory e)ev 40) /\ P(saturated_operand a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(mapped_call_signature e (strlit "stack_pop") [] [] (function_body guestFn_stack_pop) quad_shape b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=saturated_operand a1 b1' c1 d1)in *.
assert(Class:exists len,gas_cell z ev 32=panSem.Word len /\(w2n off+32<=w2n len \/ (heapEnd<=w2n off /\w2n off+32<=dimword 64+w2n(load_table(memory z)ev 40) /\P off))).
{ destruct(classic(w2n gas<18446744073709551615 \/ w2n off+32<=w2n cur \/w2n off+32<=68719476736))as[Bound|Big].
- destruct(bounded_or_existing_charge_covers en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32) ltac:(rewrite Kn by lia;exact M64) Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
exists len;split;[exact Z32|left;exact Cov].
- destruct Safe as[Low|[Old|[Span Case]]];[tauto|tauto|].
assert(Enough:w2n off+32<=dimword 64+w2n(load_table(memory z)ev 40)).
{ destruct(N.lt_ge_cases(w2n off+32)(dimword 64))as[Small|Over];[lia|].
destruct(overflow_charge_frame en z ev(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0) vr Men Evn Lb Lst Lsz Over Run)as(_ & Words).
assert(Same:gas_cell z ev 40=gas_cell e ev 40).
{ rewrite <-(Kn 40 ltac:(lia) ltac:(lia));apply Words;apply Off;lia. }
change(w2n off+32<=dimword 64+w2n(theWord(gas_cell z ev 40)));now rewrite Same. }
destruct(gas_cell z ev 32)as[len];exists len;split;[reflexivity|right;split;[change heapEnd with 33806089704;lia|auto]]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(mapped_preserved _ _ _ _ Run Men).
assert(C3:code e3=guest_table)by exact(proj1 Me3).
(* s := sat_word(start) *)
rewrite B3 in R3.
destruct(wide_decall e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(call_value a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(sat_word_result(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(saturated_operand a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
(* the reach ends at the st8 node *)
assert(C4:code e4=guest_table)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=wide_store /\u=e4).
{ destruct(reach_first _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- exact(wide_site_reached _ _ _ C4 Mq More).
- exfalso;rewrite B5 in More.
assert(Cst:code st=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(wide_seqcall st _ _ _ _ u Cst Mpc eq_refl Mq More)as(t' & _ & Rr).
destruct(reach_first _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(saturated_operand a1 b1' c1 d1);split].
- unfold gas_cell;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply bind_same|change(memory e4)with(memory z4);rewrite Mz4;exact Cov].
Qed.
End Qz1ad9.

Module Qz1ada.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qz4f9 Qz61c Qz318 Qz415 Qz44a.
Import Qzfa1 Qzfa0 Qzf8a.
Import Qzfa2 Qzf9f.
Import alist.
Import Qze7e Qze7a Qze8e Qze79 Qze77 Qz81 Qz17a Qz4a Qze7d.
Import Qzfa3 Qze74 Qze80 Qz17b Qzfa5 Qzfa7 Qzfa6 Qzf3.
Import Qzfbf Qzfc0 Qzfb4 Qz190 Qz44a Qzea Qz4f5 Qz318 Qz17c Qze78 Qzfbb Qz149 Qz3d2 Qz8b1.
Import Qz150 Qz120 Qzdb Qzfc1 Qz1ad6.
Import Qz1771.
Local Opaque evaluate guest_table guestAst.
Theorem bounded_byte_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/w2n(saturated_operand a b c d)+1<=68719476736 \/P(saturated_operand a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(gas_cell e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0 & B1 & B2 & Bc & B3 & B4 & Bs & B5).
destruct mr_callees as(Mp & Mc & Msw & Mpc & _).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,quad_shape)))by(vm_compute;reflexivity).
(* first stack_pop *)
rewrite B0 in R.
destruct(ms_decall e _ _ _ _ _ _ u C Mp Mq R)as(v1 & z1 & b1 & ls1 & rt1 & E1 & Run1 & Sh1 & R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(stack_pop_frame(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(frame_slot_read _ ev 16 sp0 Ev(scalar_frame_access _ ev 16 M1 Fr ltac:(lia) eq_refl)S16)Run1)as(G1 & C16 & Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(mapped_preserved _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia) N)). }
(* second stack_pop *)
rewrite B1 in R1.
assert(C1:code e1=guest_table)by exact(proj1 Me1).
destruct(ms_decall e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2 & z2 & b2 & ls2 & rt2 & E2 & Run2 & Sh2 & R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(stack_pop_frame(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(frame_slot_read _ ev 16 _ Ev1(scalar_frame_access _ ev 16 M2 Fr ltac:(lia) eq_refl)C16)Run2)as(G2 & _ & Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(mapped_preserved _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia) N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
(* charge_with_memory(3, start, <1,0,0,0>) *)
rewrite B2,Bc in R2.
assert(C2:code e2=guest_table)by exact(proj1 Me2).
destruct(ms_seqcall e2 _ _ _ _ u C2 Mc Mq R2)as(e3 & Call3 & R3).
destruct(call_none _ _ _ _ Call3)as(b & ls & rt & vr & z & Entry & Run & ->).
assert(FCW:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(shape_is_quad v1 Sh1)as(a1 & b1' & c1 & d1 & ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(call_value a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(call_value(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb & Lst & Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:active_child en ev)by(unfold active_child;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->gas_cell en ev o=gas_cell e ev o).
{ intros o Ho N;unfold gas_cell;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
(w2n(saturated_operand a1 b1' c1 d1)+1<=w2n cur \/w2n(saturated_operand a1 b1' c1 d1)+1<=68719476736 \/P(saturated_operand a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs & [= <-] & Look & _).
pose proof(proj1(proj2(mapped_call_signature e (strlit "stack_pop") [] [] (function_body guestFn_stack_pop) quad_shape b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=saturated_operand a1 b1' c1 d1)in *.
assert(Class:exists len,gas_cell z ev 32=panSem.Word len /\(w2n off<w2n len \/ P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(gas_cell z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/ w2n off+1<=w2n cur \/ w2n off+1<=68719476736)by tauto.
destruct(bounded_or_existing_charge_covers en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32) ltac:(rewrite Kn by lia;exact M64) Bound Al Limit Run)as[Zero|(len & Z32 & Cov & _)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(saturated_operand(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len & Z32 & Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(mapped_preserved _ _ _ _ Run Men).
assert(C3:code e3=guest_table)by exact(proj1 Me3).
(* s := sat_word(start) *)
rewrite B3 in R3.
destruct(ms_decall e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4 & z4 & b4 & ls4 & rt4 & E4 & Run4 & Sh4 & R4).
assert(FSW:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(call_value a1 b1' c1 d1)).
{ destruct E4 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
cbn;reflexivity. }
pose proof(sat_word_result(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(saturated_operand a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
(* the reach ends at the st8 node *)
assert(C4:code e4=guest_table)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=ms_store /\u=e4).
{ destruct(reach_first _ _ _ _ R4)as[(Eq & _)|(p & st & Step & More)];[rewrite <-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More)as[(<- & <-)|(p' & st' & Step' & _)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(ms_seqcall st _ _ _ _ u Cst Mpc Mq More)as(t' & _ & Rr).
destruct(reach_first _ _ _ _ Rr)as[(Eq & _)|(p' & st' & Step' & _)];[rewrite <-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(saturated_operand a1 b1' c1 d1);split].
- unfold gas_cell;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply bind_same|exact Cov].
Qed.
Theorem classified_byte_offset {F}(P:word 64->Prop)(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/P(saturated_operand a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G [Low|Fits] Al Roof At Mark.
- exact(bounded_byte_offset P e u tg ev cur gas M Fr Ev L G (or_introl Low) Al Roof At Mark).
- apply(bounded_byte_offset P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma mapped_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(bounded_byte_offset (fun off=>heapEnd<=w2n off) e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.


Theorem existing_or_nonsaturated_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/first_store_offset_fits e cur 1) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(call_value a b c d)),z) ->w2n(saturated_operand a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(classified_byte_offset (fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)
as(-> & len & off & L & O & [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.

Theorem nonsaturated_byte_offset {F}(e u:state 64 F) tg(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached ms_body e tg u ->mem_ptr_mark tg=true ->
tg=ms_store /\exists len offset,gas_cell u ev 32=panSem.Word len /\has_word u(strlit "s")offset /\w2n offset<w2n len.
Proof. intros; eapply (existing_or_nonsaturated_byte_offset e u tg ev cur gas); eauto. Qed.
End Qz1ada.

Module Qz1adb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1010 Qz81 Qz17a.
Open Scope N_scope.

(* Every point reached from a root lies in an activation reached through non-summarized calls (ProvCheck.act), or
   inside a summarized (isW) call entered from such an activation. Store bounds over act plus write summaries for the
   isW calls therefore give table_writes_separate for the whole root. *)
Section Split.
Context {F:Type}(isW:funname->bool)(rb:prog 64)(start:state 64 F).

Lemma act_step b0 e0 p(s:state 64 F) q u:act isW rb start b0 e0 p s ->lchild p s q u ->act isW rb start b0 e0 q u.
Proof.
intros A L;inversion A;subst.
- apply act0;eapply lrs;eassumption.
- eapply act1;try eassumption;eapply lrs;eassumption.
Qed.

Theorem act_split q(u:state 64 F):reached rb start q u ->
(exists b0 e0,act isW rb start b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s /\calls_here p f args /\isW f=true /\
Qz81.entry_call s f args bd ls rt /\reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;exists rb,start;apply act0;apply lr0|].
destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
- destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
+ left;exists b0,e0;exact(act_step b0 e0 p s q u A L).
+ destruct(isW f)eqn:Wf.
* right;exists b0,e0,p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|apply reached_root]]]].
* left;exists q,(set_locals ls(dec_clock s));eapply act1;[exact A|exact Here|exact Wf|exact En|apply lr0].
- right;exists b0,e0,p0,s0,f,args,bd,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]]].
Qed.

Theorem act_writes_separate(a:word 64):
(forall b0 e0 de dv s dst v,act isW rb start b0 e0(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
misses_words a dst(flatten v)) ->
(forall b0 e0 de dv s dst,act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->a<>byte_align dst) ->
(forall b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s ->calls_here p f args ->isW f=true ->
Qz81.entry_call s f args bd ls rt ->table_writes_separate bd(set_locals ls(dec_clock s))a) ->
table_writes_separate rb start a.
Proof.
intros Ws Wb Calls;split.
- intros de dv s dst v R D V.
destruct(act_split _ _ R)as[(b0 & e0 & A)|(b0 & e0 & p & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
+ exact(Ws b0 e0 de dv s dst v A D V).
+ exact(proj1(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst v Rb D V).
- intros de dv s dst R D.
destruct(act_split _ _ R)as[(b0 & e0 & A)|(b0 & e0 & p & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rb)].
+ exact(Wb b0 e0 de dv s dst A D).
+ exact(proj2(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst Rb D).
Qed.
End Split.
End Qz1adb.

Module Qz1adc.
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
Import Qz2c8 Qz31e Qz5 Qz3 Qz81 Qze1 Qz318 Qz1adb Qz61c Qz1010 Qz8b1.
Lemma reached_mark_is_lexical {F} mark allow root(start:state 64 F) q u:
forallb(excluded_entry mark allow)(functions guestAst)=true ->
forallb(excluded_entry(fun _=>false) allow)(functions guestAst)=true ->
excludes_site(fun _=>false)allow root=true ->code start=guest_table ->
reached root start q u ->mark q=true ->lreach root start q u.
Proof.
intros Marks Calls Root C R Mark;destruct(activation_split _ _ _ _ R)as[L|(site & x & f & args & b & ls & rt & At & Here & En & Inside)];[exact L|].
assert(Scope:excludes_site(fun _=>false)allow site=true).
{ clear -At Root Calls C;induction At;[exact Root|eapply exclusion_step;[exact Calls|exact(path_code _ _ C _ _ At)|eassumption|assumption]]. }
assert(A:allow f=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[excludes_site]in Scope.
- repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto.
- cbn in Scope;repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto. }
pose proof(path_code _ _ C _ _ At)as Cx.
pose proof(excluded_body mark allow Marks _ _ _ _ _ _ Cx En A)as Free.
pose proof(excluded_reach mark allow Marks _ _ _ _ (Cx:code(set_locals ls(dec_clock x))=guest_table) Free (lreach_reached _ _ _ _ Inside))as Bad;congruence.
Qed.
Definition reader_body:=function_body guestFn_copy_from_buffer.
Definition reader_mark(p:prog 64):=match p with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "buffer_read")|_=>false end.
Definition reader_helpers:=Eval vm_compute in grow_preparation 16(source_callees reader_body).
Definition reader_member:=member_name reader_helpers.
Example reader_lexical_scope:
forallb(excluded_entry reader_mark reader_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)reader_member)(functions guestAst)=true /\excludes_site(fun _=>false)reader_member reader_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma buffer_read_lexical {F}(en u:state 64 F)q:code en=guest_table ->reached reader_body en q u ->reader_mark q=true ->lreach reader_body en q u.
Proof. destruct reader_lexical_scope as(M & C & B);exact(reached_mark_is_lexical _ _ _ _ _ _ M C B). Qed.
End Qz1adc.

Module Qz1add.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Import Qz12f1 Qz1c Qz3bc Qze67 Qz4a Qze8d Qzf9a.
Import Qz12f3 Qz4f.
Import Qz12f4 Qz40.

Import Qz6f5 Qzd4.
Import Qzf9c Qz12f7.
Import Qz12f6 Qz127b.
Import Qz12f5 Qz12f8 Qz12f9 Qz12fa Qz8b1 Qz1ac6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz2ac Qz81 Qz31e Qze3 Qz54 Qz2b5 Qz17c Qzfaf SiteEm Qzfb0 Qz42.
Import Qz1acf.
Definition expansion_result_length {F}:=@Qz1acf.expansion_result_length F.
Theorem initialized_expansion_alignment {F}(start s t:state 64 F)ev rv:
mapped start ->reached Qz1e.entry_call start expand_body s ->frame_record ev ->active_child s ev ->len_aligned s ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->len_aligned t ev.
Proof.
intros M At Fr Ev(len & L & Al) Run.
destruct(em_site_aligned Qz1e.entry_call start s (proj1 M) eq_refl At)as(size & Sz & Bound & Align).
rewrite <-(n2w_w2n len)in L;rewrite <-(n2w_w2n size)in Sz.
pose proof(expansion_result_length s t ev (w2n len)(w2n size)rv (path_mapped _ _ _ _ M At) Fr Ev L Sz Run)as New.
exists(n2w(w2n len+w2n size));split;[exact New|].
rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod (w2n len+w2n size)18446744073709551616 ltac:(discriminate))as E.
pose proof(N.div_mod (w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod (w2n size)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod ((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt ((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
End Qz1add.

Module Qz1ade.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qze50 Qzdf7 Qz473 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qze8f Qze8e PlacedSites Qzfc7 Qzfc8 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz17b Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfca Qze89 Qzfcc SiteEm Qzfaf Qzf98 Qzfbc Qzfa1.
Import Qz1add Qz127b Qzd7b Qz6f5 Qzf9a Qz1011 Qz101e Qzfc9 Qzf9e Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qz173 Qz55 Qzf9f Qzdd Qzdb Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz318 Qz1010 Qz31e.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem returndata_copy_span {F}(e u:state 64 F) q args(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
lreach(function_body guestFn_op_returndatacopy)e q u ->calls_here q(strlit "memcpy")args ->
placed_frame_buffer u ev ->forall dst src sz,extra.OPT_MMAP(eval u)args=Some[ValWord dst;ValWord src;ValWord sz] ->
w2n(load_table(memory u)ev 24)<=w2n dst /\w2n dst+w2n sz<=w2n(load_table(memory u)ev 24)+w2n(load_table(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Here Buf.
destruct(gas_cell e ev 16)as[sp0]eqn:S16;destruct(gas_cell e ev 24)as[mem]eqn:M24;destruct(gas_cell e ev 40)as[cap]eqn:M40.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold function_body in R;cbn[guestFn_op_returndatacopy body]in R.
(* mstart := stack_pop() *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & En1 & E1 & Sh1 & R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1 & S1 & G1).
destruct(shape_is_quad v1 Sh1)as(a & b & c & d & ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
(* rstart := stack_pop() *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R1)as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & En2 & E2 & Sh2 & R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "rstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2 & S2 & G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
(* size := stack_pop() *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R2)as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & En3 & E3 & Sh3 & R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3 & S3 & G3).
destruct(shape_is_quad v3 Sh3)as(h & i & j & k & ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite cont_key by discriminate;unfold s2;rewrite cont_key by discriminate;unfold s1;exact(cont_here _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(cont_here _ _ _ _)).
assert(Dsat:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
(* n := sat_word(size) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R3)as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & En4 & E4 & Sh4 & R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4 & Mz4).
destruct(entry_locals s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(call_value h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
(* w := words_of(n) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R4)as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & En5 & E5 & Sh5 & R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5 & Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !cont_key by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !cont_key by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(saturated_operand h i j k)))by(unfold s5;rewrite cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _)).
(* x := extend_memory_cost1(mstart,size) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R5)as[(-> & _)|(b6 & ls6 & rt6 & v6 & z6 & En6 & E6 & Sh6 & R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6 & Mz6).
destruct(entry_locals s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply quote_one_size in Q6;[|exact(proj1 W5)];destruct Q6 as(fee & dl & -> & Bd).
assert(Cov:fee<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5 & M5 & G5 & C24 & C32 & C40).
refine(single_range_fits _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold active_child;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
(* gas cell through the prefix *)
assert(Gas6:gas_cell s6 ev 64=panSem.Word gas).
{ unfold gas_cell,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite cont_key by discriminate;unfold s5;exact(cont_here _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(cont_here _ _ _ _)).
(* cost := add_sat(3+3w, x.0) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R6)as[(-> & _)|(b7 & ls7 & rt7 & v7 & z7 & En7 & E7 & Sh7 & R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7 & Mz7).
assert(Dadd:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7 & A7 & _ & _).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(entry_locals s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as <-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:has_word aen(strlit "b")fee)by(unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,has_word aen(strlit "a")xa)by(eexists;unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa & Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:gas_cell s7 ev 64=panSem.Word gas)by(unfold gas_cell,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
(* charge_gas(cost) *)
destruct(lreach_seq _ _ _ _ _ R7)as[(-> & _)|[Rl|(w8 & E8 & R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8 & ls8 & rt8 & v8 & z8 & En8 & Eb8 & ->).
assert(Dcg:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(entry_locals s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite cont_here;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7 & M7 & G7 & C24_7 & C32_7 & C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(charge_gas_debit gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after & _ & Debit).
assert(Fin:fee<>gas_ceiling_word).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z7 xa gas_ceiling_word(ValWord tot)Ha Hb E7 NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(charge_gas_frame gen z8 ev v8 EvG Eb8)as(Gz8 & Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(mapped_preserved _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold gas_cell,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite cont_key by discriminate;exact Lx6).
(* rs := sat_word(rstart); endp := add_sat(rs,n) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R8)as[(-> & _)|(b9 & ls9 & rt9 & v9 & z9 & En9 & E9 & Sh9 & R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "sat_word")_ b9 ls9 rt9(strlit "rs")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9 & Mz9).
set(s9:=set_var _ _ _)in R9,W9.
destruct(lreach_deccall _ _ _ _ _ _ _ _ R9)as[(-> & _)|(b10 & ls10 & rt10 & v10 & z10 & En10 & E10 & Sh10 & R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "endp")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10 & Mz10).
set(s10:=set_var _ _ _)in R10,W10.
assert(Lx10:FLOOKUP(locals s10)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s10,s9;rewrite !cont_key by discriminate;exact Lx8).
(* return-buffer guard *)
destruct(lreach_seq _ _ _ _ _ R10)as[(-> & _)|[Rl|(w11 & E11 & R11)]];[notsite Here| |].
{ destruct(lreach_if _ _ _ _ _ _ Rl)as[(-> & _)|(gw & _ & Rb)];[notsite Here|].
destruct(negb _);apply lreach_leaf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)|subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
apply if_raise_none in E11;subst w11.
(* extend_memory(x.1) *)
destruct(lreach_seq _ _ _ _ _ R11)as[(-> & _)|[Rl|(w12 & E12 & R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12 & ls12 & rt12 & v12 & z12 & En12 & Eb12 & ->).
assert(Dem:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(entry_locals s10 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W10)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx10;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W10 as(C10 & M10 & G10 & C24_10 & C32_10 & C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:has_word een(strlit "expand_by")dl)by(unfold een,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:gas_cell z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite <-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev (w2n cur)(w2n dl) v12 M10 Fr);[unfold active_child;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:active_child z12 ev).
{ unfold active_child;rewrite(expansion_export een z12 (strlit "ev")v12 ltac:(cbn;auto 12) C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s10)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(saturated_operand h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !cont_key by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !cont_key by discriminate;unfold s6,s5;rewrite !cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !cont_key by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !cont_key by discriminate;unfold s6;rewrite cont_key by discriminate;exact Lm5. }
(* if n<>0: ms := sat_word(mstart); memcpy *)
destruct(lreach_seq _ _ _ _ _ R12)as[(-> & _)|[Rl|(w13 & E13 & R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> & _)|[Rl|(w14 & _ & Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply lreach_leaf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_if _ _ _ _ _ _ Rl)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rb)as[(-> & _)|(b14 & ls14 & rt14 & v14 & z14 & En14 & E14 & Sh14 & R14)];[notsite Here|].
apply lreach_plain2 in R14;destruct R14 as(-> & ->).
assert(C12:code s12=guest_table)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(entry_locals s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(call_value a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z14 a b c d v14 FLm E14)as ->.
destruct(reader_keep s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14 & Gz14).
assert(NZ:saturated_operand h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(u:=set_var(strlit "ms")(ValWord(saturated_operand a b c d))(set_locals(locals s12)z14)).
set(mem_now:=load_table(memory u)ev 24).
assert(U24:gas_cell u ev 24=panSem.Word mem_now)by apply load_cell_word.
assert(U32:gas_cell u ev 32=panSem.Word(cur+dl)%w)by(unfold gas_cell,u;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:active_child u ev)by(unfold active_child,u;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[calls_here]in Here;destruct Here as[_ Ea];subst args.
intros dst src sz A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
destruct(add_inputs _ _ _ _ A1)as(aa1 & bb1 & L1 & B1 & Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
unfold u in B1;cbn[eval]in B1;rewrite cont_here in B1;injection B1 as <-.
unfold u in A3;cbn[eval]in A3;rewrite cont_key in A3 by discriminate;rewrite Ln12 in A3;injection A3 as <-.
assert(End:load_table(memory u)ev 32=(cur+dl)%w)by(unfold load_table;unfold gas_cell in U32;rewrite U32;reflexivity).
change(placed_frame_buffer u ev)in Buf;destruct Buf as(ptr & Ptr & BaseLow & Length & Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+saturated_operand a b c d)%w=w2n mem_now+w2n(saturated_operand a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End Qz1ade.

Module Qz1adf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz12d2 Qz12c1 Qze6f Qze93 Qz2c2 Qz8b1 Qzd4 Qz1443 Qz2b5 Qz378 Qz165e Qz473 Qz5 Qz81 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition buffered_keys:=List.map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
Lemma buffered_cells_transfer {F}(s t:state 64 F) ev rec:
(forall k,List.In k buffered_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off) ->buffered_stack s ev rec ->buffered_stack t ev rec.
Proof.
intros Keys Field ((Ev & Cur & (w & Ew) & base & ht & cap & fp & sp & B & H & C & Rest) & Buf).
split;[unfold startup_stack,active_child,empty_word,placed_stack|].
- rewrite !Keys by(cbn;tauto);split;[exact Ev|split;[exact Cur|split;[exists w;exact Ew|]]].
exists base,ht,cap,fp,sp;rewrite !Field by lia;exact(conj B(conj H(conj C Rest))).
- apply(buffer_fields_transfer s t ev);[apply Keys;cbn;tauto|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
Qed.
Definition temporary_heap_builtin f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release").
Lemma temporary_builtin_checks f:temporary_heap_builtin f=true ->
returning_memory_reader 6 f=true /\primitive_evm_safe_callee 6 f=true /\
List.forallb(fun k=>preserves_key k 7 f)buffered_keys=true.
Proof.
unfold temporary_heap_builtin;rewrite !Bool.orb_true_iff,!bool_decide_spec;
intros[[->| ->]| ->];vm_compute;repeat split;reflexivity.
Qed.
Theorem temporary_heap_buffered {F}(s t:state 64 F)f (vs:list(panSem.v 64))(b:prog 64) ls rt r ev rec:
temporary_heap_builtin f=true ->code s=guest_table ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->
evaluate(b,s)=(r,t) ->finish_or_error r ->buffered_stack s ev rec ->buffered_stack t ev rec.
Proof.
intros Built C Found Run Flow;destruct(temporary_builtin_checks _ Built)as(Read & NoErr & K).
apply(buffered_cells_transfer s t ev rec).
- intros key I;exact(preserves_key_sound key 7 f ((proj1(List.forallb_forall _ _))K key I) vs b ls rt Found s t r C Run).
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ intros off _;unfold gas_cell;set(addr:=(ev+n2w off)%w).
exact(returning_memory_reader_sound b s (word_points_to addr(memory s addr)) 6 C f vs b ls rt Read Found s t rv(reached_root _ _) Run eq_refl).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_safe_callee_sound 6 f NoErr vs b ls rt Found s t ex C Run).
Qed.
End Qz1adf.

Module Qz1ae0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz81 Qz54 Qz1b3 Qz1a9 Qz1b4 Qzf Qz1da Qzf46 Qz2e5 Qzf49 Qz3b8 Qz3b7 Qz330.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges (invokes_name(strlit "op_dispatch")) frame_iteration frame_dispatch_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q (s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->state_frame u=state_frame s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_ & ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->state_frame u=state_frame s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->state_frame u=state_frame s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->state_frame t=state_frame s.
Proof.
intros R.
repeat lazymatch type of R with
| _ => first[
lazymatch type of R with follows_route _ _ ?src _ _ => let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in
destruct R as(q & u & Child & Edge & R);injection Child as <-;
assert(E:state_frame u=state_frame src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])
end |fail 1]
end.
destruct R as(_ & ->);congruence.
Qed.
End Qz1ae0.

Module Qz1ae1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz81 Qz1b4 Qzf Qz1da Qzf46 Qz2e5 Qz54 Qz8b1 Qz12d5 Qz127b Qz1a9.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3b8 Qz3b7 Qz1b3.
Definition dispatch_edges:=Qz1ae0.dispatch_edges.
Example dispatch_iteration_route:unique_route dispatch_edges (invokes_name(strlit "op_dispatch")) frame_iteration frame_dispatch_call.
Proof. exact (@Qz1ae0.dispatch_iteration_route). Qed.
Lemma first_frame_edge {F} p q (s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->state_frame u=state_frame s.
Proof. exact (Qz1ae0.first_frame_edge p q s u). Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->state_frame u=state_frame s.
Proof. exact (Qz1ae0.decl_frame_edge k sh e p s u). Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->state_frame u=state_frame s.
Proof. exact (Qz1ae0.if_frame_edge g p q t s u). Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->state_frame t=state_frame s.
Proof. exact (Qz1ae0.dispatch_route_frame s t). Qed.
End Qz1ae1.

Module Qz1ae2.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qz8b1 Qz3bc Qz76 Qz2e1 Qz2ef Qzddd.
Import Qzf26 Qzf21 Qze6f.
Import Qz127b Qz1ac7 Qzf98 Qz1abd Qzd7b Qz6f5 Qz12d2 Qz12c1 Qz1ac9 Qz12d4 Qzf99 Qzf9a Qz1ac4 Qz1ac5 Qz1ac6 Qz1abc.
Lemma expansion_stack_memory {F}(s t:state 64 F)ev rec:
frame_record ev ->guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
expansion_memory s t ev ->startup_stack s ev rec ->startup_stack t ev rec.
Proof.
intros Fr (h & fp & top & (Hp & Fp & Top) & _ & _ & Start & Order & Roof & _) Keys (Heap & High) (Ev & Cur & Empty & Stack).
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & height & cap & old & sp & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as <-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.
Theorem buffered_expansion_stack {F}(v out:state 64 F) ev rec amount val:
mapped v ->frame_record ev ->guest_arenas v ->
placed_frame_buffer v ev ->has_word v(strlit "expand_by")amount ->
w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64 ->
startup_stack v ev rec ->evaluate(expand_body,v)=(Some(panSem.Return val),out) ->startup_stack out ev rec.
Proof.
intros Mv Ev Arena (fp & Fp & Floor & Length & Cap) Sz Safe Stack Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(startup_stack_data v out ev rec);[|exact Stack]. pose proof(zero_expansion_frame v out _ Sz Expand)as E;change(memory_globals(state_frame out)=memory_globals(state_frame v));now rewrite E.
- pose proof Stack as(Active & _ & _ & _ & _ & _ & f & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & Floor' & Ord & Below).
rewrite Fp in Fp';injection Fp' as <-.
apply(expansion_stack_memory v out ev rec Ev (expansion_arenas v out val Mv Arena Expand)).
+ intros key Key;exact(expansion_export v out key val Key (proj1 Mv) Expand).
+ set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
* exact(within_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia) Expand).
* exact(growing_expansion_memory v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand).
+ exact Stack.
Qed.
End Qz1ae2.

Module Qz1ae3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Import Qz1abf Qz1ac2.
Import HostMemory.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ac0 Qz49 Qz1ab4 Qz12c1 Qz1ac9 Qz1ac1.
Import Qz1aca Qz1ae2 Qz12d4 Qz12d2 Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached Qz1e.entry_call start frame_dispatch_call s.
Variables ev rec:word 64.
Hypothesis Fr:frame_record ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>buffered_stack x ev rec.




End Handler.
End Qz1ae3.

Module Qz1ae4.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Import Qz1abf Qz1ac2.
Import HostMemory.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import lemmas.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1adc Qz1011 Qz1010 Qz61c Qz1ade.
Import Qz1adf Qzf47 Qz1ae1 Qz5f7 Qz1b4 Qz2e5 Qz1ae3.
Definition mcopy_body:=function_body guestFn_op_mcopy.
Definition mcopy_mark(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") &&
(match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end ||
match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end)
|_=>false end.
Lemma mcopy_mark_call p:mcopy_mark p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold mcopy_mark;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E & _) & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition mcopy_helpers:=Eval vm_compute in grow_preparation 16(source_callees mcopy_body).
Definition mcopy_member:=Qz2c8.member_name mcopy_helpers.


Example mcopy_scope:forallb(excluded_entry mcopy_mark mcopy_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)mcopy_member)(functions guestAst)=true /\excludes_site(fun _=>false)mcopy_member mcopy_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example mcopy_lookup:FLOOKUP guest_table(strlit "op_mcopy")=Some([],(mcopy_body,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1ae4.

Module Qz1ae5.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz3e1 Qz14ef Qz19d6 Qz19ea Qzef5 Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50 Qzf50.
Import SourceSemantics.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz23 Qz450 Qz5d5.
Local Opaque guestAst.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85 Qz18.
Import Qz1ab3 Qz1ab4 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abc Qz1abe Qzf98 Qzfa2 Qz127b Qz1abd Qz63 Qz2c0 Qz6f5.
Import Qz1abf Qz1ac2.
Import HostMemory.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import lemmas.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1adc Qz1011 Qz1010 Qz61c Qz1ade.
Import Qz1adf Qzf47 Qz1ae1 Qz5f7 Qz1b4 Qz2e5 Qz1ae3.
Import Qz1ae4 Qz2b5.

Definition mcopy_temporary_scope : prog 64 :=
(DecCall (strlit "mark") One (strlit "heap_mark") []
(DecCall (strlit "tmp") One (strlit "alloc") [(Var Local (strlit "n"))]
(Seq
(Call (Some (None, ( None))) (strlit "memcpy") [(Var Local (strlit "tmp")); (Op asm.Add [(panLang.Load One (Op asm.Add [(Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (Var Local (strlit "s"))]); (Var Local (strlit "n"))])
(Seq
(Call (Some (None, ( None))) (strlit "memcpy") [(Op asm.Add [(panLang.Load One (Op asm.Add [(Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (Var Local (strlit "d"))]); (Var Local (strlit "tmp")); (Var Local (strlit "n"))])
(Call (Some (None, ( None))) (strlit "heap_release") [(Var Local (strlit "mark"))]))))).
Definition mcopy_temporary_site(p:prog 64):=match p with
|DecCall name _ f [] _=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=mcopy_temporary_scope)
|_=>false end.
Lemma mcopy_temporary_site_exact p:mcopy_temporary_site p=true ->p=mcopy_temporary_scope.
Proof. unfold mcopy_temporary_site;destruct p;try discriminate;match goal with |-context[match ?es with []=>_ | _=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_ & E);now apply bool_decide_spec in E. Qed.
End Qz1ae5.

Module Qz1ae6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz81 Qz55 Qz473 Qz477 Qz478.
Open Scope N_scope.
Local Opaque evaluate.

Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->post s ->post t.
Lemma discard_flow f args (s t:state 64 F) r:
(forall b ls sh o u,Qz81.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->
finish_or_error o ->post u) ->
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz81.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-];exact(same u (set_locals(locals s)u) eq_refl (Fn _ _ _ _ _ Enter B I)).
- injection E as <- <-;match goal with |-post ?endp=>exact(same u endp eq_refl (Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma binding_flow key sh f args tail (s t:state 64 F) r:
(forall b ls rt,Qz81.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->launch_flow o ->post z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->post u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(Call b ls rt ltac:(exists vs;auto))as(Tail & Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as <- <-;match goal with |-post ?endp=>exact(same z endp eq_refl (Tail v u z o B Z Flow))end.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with |-post ?endp=>exact(same u endp eq_refl (Raised exn u B))end.
Qed.
End local_rules.
End Qz1ae6.

Module Qz1ae7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz121e Qz11c7 Qz624 Qz625 Qz927 Qzd2a Qz18 Qz1e Qz5 Qz3 Qz23 Qz450 Qz81 Qz159 Qz4f.
Open Scope N_scope.
Definition blob_price_binding(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma initialized_blob_observer:
digit_observer_checked blob_price_binding=true /\blob_price_binding blob_price_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_blob_words input ctxt s0 k en t pl rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
digit_workspace_before start pl ->reached Qz1e.entry_call start blob_price_body en ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory en a.
Proof.
intros D start Dig At Run a Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct initialized_blob_observer as(Checked & Mark).
destruct(reached_digit_workspace start en blob_price_binding blob_price_body M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) Checked Mark At)as(ws & Heap & Name & _).
apply(blob_price_high_words start en t ws rv M At Name Run).
exact(N.le_trans _ _ _ (Dig ws Heap) Above).
Qed.
End Qz1ae7.

Module Qz1ae8.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Lemma bank_pc_store {F}(origin s t:state 64 F)ev rec a e r:
frame_record ev ->w2n rec+104<=w2n ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
bank_words origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->bank_words origin t ev rec.
Proof.
intros Fr Gap A Width ((St & Bank & Rc) & Old) E;destruct St as(V & Cur & Empty & Stack).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->gas_cell t ev i=gas_cell s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
assert(Watch:forall a,record_observation ev rec a ->memory t a=memory s a).
{ intros a0 [(i & L & ->)|Hi];apply Keep;[left|right];rewrite Off by lia;[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
exists ev,rec;unfold active_child;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Fld:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Watch;left;eauto).
destruct Tag as[Root|Safe];[left;now rewrite Fld by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Fld by lia.
- intros a0 W;rewrite Watch by exact(proj1 W);exact(Old a0 W).
Qed.

Lemma bank_regions {F} root(start origin:state 64 F)ev rec (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall p,leaf p=true ->preserves_phrase root start (fun x=>bank_words origin x ev rec) p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start (fun x=>bank_words origin x ev rec) p.
Proof.
intros M Fr Gap Special p Check.
set(P:=fun x=>bank_words origin x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(bank_words_data origin x y ev rec Eq)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r y At (L & Seen) Run Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(executing_stack_phrase q x y ev rec fuel r Old Mx Fr (proj1 L)(proj1(proj2 L))(proj2(proj2 L))Run Flow)|].
intros a A;exact(eq_trans(stack_phrase_cells q x y ev rec fuel r Old Mx Fr Gap L Run Flow a(proj1 A))(Seen a A)).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(bank_words_data origin x z ev rec Eq L).
+ refine(checked_function_invocation root start P T stack_effect _ M fuel site f args Write Here).
intros q fn argv Eff Call x body ls rt r z At (L & Seen) Enter E Flow;split.
* exact(executing_stack_writer root start ev rec M Fr q fn argv Eff Call x body ls rt r z At L Enter E Flow).
* intros a W;exact(proj2(stack_writer_cell root start ev rec a (memory origin a) M Fr Gap (proj1 W) q fn argv Eff Call x body ls rt r z At (conj L(Seen a W)) Enter E Flow)).
Qed.
Theorem jump_bank_body {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap L Run Flow.
refine(bank_regions _ s origin ev rec jump_dest_write 2 M Fr Gap _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
refine(bank_pc_store origin x y ev rec _ _ res Fr Gap (gas_address_eval x _ ev 0 (proj1(proj1(proj1 Live)))) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz1ae8.

Module Qz1ae9.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1ae8 Qz1582 Qzf33.
Theorem jump_frame_banks {F} conditional(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>bank_words s x ev rec) r Route Look eq_refl M
(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_bank_body conditional s (set_locals FEMPTY(dec_clock en)) u ev rec o M Fr Gap
(conj Live(fun _ _=>eq_refl)) Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(jump_byte conditional)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
End Qz1ae9.

Module Qz1aea.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import Qz1959 Qz1ae9 Qz1582 Qz189e.
Definition after_jump_bank_cases {F}(s t:state 64 F) k:=cleanup_step s t k \/
exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87.



Lemma fetched_byte_agrees {F}(s:state 64 F) pc pc' (b b':word 8):
eval s(gas_load(strlit "ev")0)=Some pc ->eval s(gas_load(strlit "ev")0)=Some pc' ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(frame_call_state(before_selection s)pc')frame_opcode_fetch=Some(ValWord(w2w b')) ->w2n b=w2n b'.
Proof.
intros P P' B B';rewrite P in P';injection P' as <-;rewrite B in B'.
assert(E:(w2w b:word 64)=w2w b')by(unfold ValWord in B';congruence).
change(n2w(w2n b)=n2w(w2n b'):>word 64)in E;apply(f_equal w2n)in E.
rewrite !w2n_n2w,!N.mod_small in E by(pose proof(w2n_lt b);pose proof(w2n_lt b');change(dimword 8)with 256 in *;change(dimword 64)with 18446744073709551616;lia);exact E.
Qed.
Lemma jump_step_observations {F}(s t:state 64 F) ev rec k:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
unplaced_iteration s t k ->after_jump_bank_cases s t k \/bank_words s t ev rec.
Proof.
intros M Fr Gap L Run Work [Clean|(pc & b & Pc & Fetch & Bad)];[left;now left|].
destruct(N.eq_dec(w2n b)86)as[Plain|N86];[|destruct(N.eq_dec(w2n b)87)as[Cond|N87]].
3:{left;right;exists pc,b;auto. }
all:destruct(frame_iteration_split s t k (proj1 M) Run Work)as[Clean|(p & u & byte & j & P & B & Call & W & End & Cost)];[left;now left|].
all:right;pose proof(fetched_byte_agrees s pc p b byte Pc P Fetch B)as Eq.
all:change(eval(frame_call_state(before_selection s)p)frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in B.
all:rewrite <-Eq in B;first[rewrite Plain in B;pose proof(jump_frame_banks false _ u ev rec B M Fr Gap L Call)as Live|
rewrite Cond in B;pose proof(jump_frame_banks true _ u ev rec B M Fr Gap L Call)as Live].
all:exact(bank_words_data s u t ev rec(f_equal (@memory_globals F)End)Live).
Qed.
End Qz1aea.

Module Qz1aeb.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Import Qz1aea Qz3b9 Qz3c3 Qz1ae8.
Lemma scratch_frame_slots {F}(s t:state 64 F) ev:
frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i.
Proof. intros (Lo & Hi & _) Keep i H;apply Keep;rewrite frame_slot_offset;[lia|change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia]. Qed.
Theorem scratch_frame_bank {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
bank_words origin s ev rec ->bank_words origin t ev rec.
Proof.
intros Fr Gap G Keep (((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
pose proof(scratch_frame_slots s t ev Fr Keep)as Fields.
assert(R:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold active_child;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma scratch_frame_spendable {F}(s t:state 64 F)ev:frame_record ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->spendable t ev=spendable s ev.
Proof. intros Fr Keep;unfold spendable,Qz3b9.cell_nat;rewrite !(scratch_frame_slots s t ev Fr Keep) by lia;reflexivity. Qed.
End Qz1aeb.

Module Qz1aec.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze6e Qze6d Qze67 Qz4c4.
Import Qzf23 Qzf24 Qzf21 Qze6f Qzde Qz68.
Import Qz55 Qz149 Qz3d2 Qze68 Qz127b Qze73 Qz6f5 Qze72.
Import Qz3b9 Qz3c3 Qz18e Qz1bd.
Lemma push_spendable {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=64 \/i=192 ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slots:forall i,i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s). }
unfold spendable,Qz3b9.cell_nat;now rewrite !Slots by auto.
Qed.
End Qz1aec.

Module Qz1aed.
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
Import Qz2ec Qzec Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz1a9 Qz54 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz8c Qzeb Qz18e Qzde Qz68 Qz8b1.
Local Opaque evaluate guest_table.
Lemma charge_spendable {F}(s t:state 64 F) ev amount rv:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n amount=spendable s ev.
Proof.
intros M Fr Ev Amt Run.
destruct(gas_cell s ev 64)as[before]eqn:R.
assert(D:memaddrs s(ev+n2w 64)%w)by(apply(scalar_frame_access _ _ _ M Fr);[lia|reflexivity]).
destruct(charge_gas_debit s t ev before amount rv Ev Amt (frame_slot_read _ ev _ _ Ev D R) Run)as(after & A & Used).
destruct(charge_gas_frame s t ev rv Ev Run)as(G & W).
assert(Keep:gas_cell t ev 192=gas_cell s ev 192).
{ apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qz3b9.cell_nat;rewrite Keep,R;change(gas_cell t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma advance_spendable {F}(s t:state 64 F) ev rv:
active_child s ev ->evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->
spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,Qz3b9.cell_nat,gas_cell.
rewrite(proj1(pc_add_keeps_gas s t ev rv Ev Run)).
rewrite(proj1(pc_add_keeps_slot s t ev rv 192 ltac:(vm_compute;reflexivity) ltac:(discriminate) Ev Run));reflexivity.
Qed.
End Qz1aed.

Module Qz1aee.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qz1576 Qze6e Qz4c4 Qze93 Qz17b Qze6f ProtectedGlobal Qz2c2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1577 Qz1aec Qz1aed Qz3c3 Qz3b9 Qz68 Qz4c6 Qz190 Qz491 Qzeb.
Definition neutral_stack_call f:=existsb(fun k=>bool_decide(f=k))(map strlit["stack_push";"stack_pop";"pc_add"]).
Lemma neutral_stack_invocation {F} root(start:state 64 F) ev rec amount:
mapped start ->frame_record ev ->forall site f args,neutral_stack_call f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>startup_stack x ev rec /\spendable x ev=amount) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit (St & Bal) Enter Body Good.
apply existsb_exists in Check as(k & Member & Id);apply bool_decide_spec in Id;subst k.
assert(Effect:stack_effect f=true)by(destruct Member as[<-|[<-|[<-|[]]]];reflexivity).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Stz:startup_stack z ev rec).
{ exact(proj1(stack_call_catalog_observation root start x ev rec M Fr site f args Effect Here x p ls rt o z Visit
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter Body Good)). }
split;[exact Stz|rewrite <-Bal].
set(en:=set_locals ls(dec_clock x))in Body;destruct St as(V & _ & _ & Stack).
destruct Member as[<-|[<-|[<-|[]]]].
- destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_spendable en z ev o Mx Fr V Stack Width Body Good).
- assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv V Read Body)as(_ & _ & Keep).
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite !Keep by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate).
reflexivity.
+ pose proof(pop_exception_memory en z tag ex (proj1 Mx) Body)as Eq.
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
- assert(D:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ exact(advance_spendable en z ev rv V Body).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_pc_add) eq_refl en z ex (proj1 Mx) Body).
Qed.
Theorem neutral_stack_phrase {F} stmt(s t:state 64 F) ev rec fuel r:
checked_effects(effect_function neutral_stack_call fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
startup_stack t ev rec /\ spendable t ev=spendable s ev.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>startup_stack x ev rec /\ spendable x ev=spendable s ev).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ (St & Bal);split;[exact(startup_stack_data x y ev rec Eq St)|].
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport neutral_stack_call _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live eq_refl) Run Flow).
exact(neutral_stack_invocation stmt s ev rec (spendable s ev) M Fr).
Qed.
End Qz1aee.

Module Qz1aef.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz1577 Qz1576 Qze93.
Import Qzf34 Qzf36.
Import SourceSemantics.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d Qz1aeb Qz189e Qz1ae8 Qz1aee Qz3c3 Qz3b9.
Definition calldata_buffer_head(p:prog 64):=match p with
|DecCall mark _ f [] (DecCall tmp _ g [panLang.Const w] _)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32)
|_=>false end.
Example calldata_buffer_observed:digit_observer_checked calldata_buffer_head=true /\calldata_buffer_head calldata_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma calldata_to_push input ctxt s0 k s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start calldata_suffix s ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
exists u z:state 64 HostMemory.HostMemory,mapped u /\globals u=globals s /\(forall a,scratchStart<=w2n a ->memory u a=memory s a) /\
evaluate(calldata_push_end,u)=(r,z) /\memory_globals t=memory_globals z.
Proof.
intros D start Site Run Good.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(reached_digit_workspace start s calldata_buffer_head _ M0 (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)
(proj1 calldata_buffer_observed)(proj2 calldata_buffer_observed)Site)as(ws & _ & _ & hp & Hp & _ & Hi).
assert(Buf:exists (x last:state 64 HostMemory.HostMemory),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
exists u,z;split;[exact Mu|split;[exact Gl|split;[|exact(conj Tail(eq_trans End Last))]]].
intros a High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia].
Qed.
End Qz1aef.

Module Qz1af0.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qz1576 Qze6e Qz4c4 Qze93 Qz17b Qze6f ProtectedGlobal Qz2c2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1577 Qz1aec Qz1aed Qz3c3 Qz3b9 Qz4c6 Qz190 Qz491.
Import Qz1aee Qz8c Qz18e Qzde Qz68 Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Definition plain_return (q:prog 64):=match q with panLang.Return _=>true|_=>false end.
Lemma plain_return_shape q:plain_return q=true ->exists a,q=panLang.Return a.
Proof. destruct q;cbn;intros H;try discriminate H;eauto. Qed.
Definition charged_leaf_price fuel p:=match single_push p with
|Some(exist _ (f,(_,q)) _)=>if plain_return q then match FLOOKUP guest_table f with
|Some(_,(body,_))=>match first_debit body with
|Some(exist _ (w,tail) _)=>if checked_effects(effect_function neutral_stack_call fuel)tail then Some w else None
|_=>None end|_=>None end else None|_=>None end.
Definition charged_route_price fuel (b:word 8):=match dispatch_route (w2w b:word 64) dispatcher with
|Some(_,Some p)=>charged_leaf_price fuel p|_=>None end.

Lemma literal_call_prefix {F} f arg pc ls sh rest(s t:state 64 F)rv:
code s=guest_table ->lookup_code guest_table f [ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq(panLang.Call(Some(None,None)) f [panLang.Const arg])rest,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(panLang.Call(Some(None,None))f[panLang.Const arg],s)=(None,set_locals(locals s)u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return rv),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E |- *;cbn[evaluate_body extra.OPT_MMAP eval]in E |- *;
rewrite C in E |- *;cbn[option.OPTION_BIND]in E |- *;rewrite L in E |- *.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E |- *.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Lemma charged_reached_debit {F} root(start:state 64 F) w tail(s t:state 64 F) ev rec rv:
(forall (x u:state 64 F) v,reached root start tail x ->mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->reached root start (charge_first(strlit "charge_gas")w tail)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intros Static At M Fr (V & Cur & Empty & Stack) Run.
destruct(literal_call_prefix _ _ _ _ _ _ s t rv (proj1 M)(literal_charge_lookup w)Run)as(v & x & Charge & Prefix & End).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
assert(Amt:has_word en(strlit "amount")w)by(unfold en,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(charge_spendable en x ev w v M Fr V Amt Charge)as Pay.
destruct(charge_gas_frame en x ev v V Charge)as(G & W).
set(paid:=set_locals(locals s)x)in End.
assert(Slots:forall i,In i [8;16;232] ->gas_cell paid ev i=gas_cell s ev i).
{ intros i In;apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
destruct In as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Placed:startup_stack paid ev rec).
{ change(globals paid=globals s)in G;unfold startup_stack,active_child,empty_word in *;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & sp & cap & fp & top & B & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;auto);rewrite G;auto. }
pose proof(Static paid t rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Prefix)) (mapped_preserved _ en _ _ Charge M) Fr Placed End)as Eq.
rewrite Eq;exact Pay.
Qed.

Lemma charged_tail_debit {F} w tail(s t:state 64 F) ev rec rv:
(forall (x u:state 64 F) v,mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof. intros Pay;apply(charged_reached_debit (charge_first(strlit "charge_gas")w tail) s w tail s t ev rec rv);[intros x u v _;apply Pay|apply reached_root]. Qed.

Lemma charged_return_body {F} fuel w tail(s t:state 64 F) ev rec rv:
checked_effects(effect_function neutral_stack_call fuel)tail=true ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intro Check;apply charged_tail_debit;intros x u v M Fr St E.
exact(proj2(neutral_stack_phrase tail x u ev rec fuel _ Check M Fr St E Logic.I)).
Qed.

Theorem charged_route_return {F} fuel b price w(s t:state 64 F) ev rec:
charged_route_price fuel b=Some w ->mapped s ->frame_record ev ->startup_stack s ev rec ->
event_step s t(opcode_returned b price) -> spendable t ev+w2n w=spendable s ev.
Proof.
intros Quote M Fr Stack (pc & z & rv & Pc & Fetch & Work & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Run.
unfold charged_route_price in Quote;destruct(dispatch_route _ _)as[[cost [p|]]|]eqn:R;try discriminate Quote.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Route & _);rewrite Route in Run.
unfold charged_leaf_price in Quote;destruct(single_push p)as[[[f [args q]] Shape]|];[|discriminate Quote].
destruct(plain_return q)eqn:RetQ;[|discriminate Quote].
destruct(plain_return_shape _ RetQ)as(a & ->).
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn;[|discriminate Quote].
destruct(first_debit body)as[[[amount tail] Code]|];[|discriminate Quote].
destruct(checked_effects _ tail)eqn:Static;[injection Quote as ->|discriminate Quote].
rewrite Shape in Run;destruct(call_then_return _ _ _ _ _ _ Run)as(vs & body' & ls & sh' & v & u & Args & Look & Body & Ret).
assert(C:code en=guest_table)by exact(proj1 M).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->;rewrite Code in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(charged_return_body fuel w tail entry u ev rec v Static M Fr Stack Body)as Pay.
cbn [snd] in Ret.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _ <-.
change(spendable(state_frame t)ev+w2n w=spendable s ev);rewrite End;exact Pay.
Qed.
End Qz1af0.

Module Qz1af1.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qz1576 Qze6e Qz4c4 Qze93 Qz17b Qze6f ProtectedGlobal Qz2c2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz1577 Qz1aec Qz1aed Qz3c3 Qz3b9 Qz4c6 Qz190 Qz491.
Import Qz1aee Qz8c Qz18e Qzde Qz68 Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Lemma pop_bind_gas_reached {F} root(start:state 64 F) key sh tail(s t:state 64 F) ev rec rv:
reached root start (DecCall key sh (strlit "stack_pop")[] tail)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(DecCall key sh (strlit "stack_pop")[] tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\startup_stack x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
reached root start tail x /\evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros At M Fr (V & Cur & Empty & St) Run;destruct(binding_return_frame _ _ _ _ _ root start s t rv At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & _ & Pop & Site & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(stack_pop_placed en mid ev (Some(panSem.Return val)) M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
exists x,last;split;[exact(mapped_preserved _ en _ _ Pop M)|split].
- unfold startup_stack,active_child,empty_word in *;change(globals x=globals s)in G;rewrite G;auto.
- assert(Same:spendable mid ev=spendable s ev).
{ unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);reflexivity. }
split;[exact Same|split;[|exact(conj Site Body)]].
unfold leave_local;repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;reflexivity.
Qed.
Lemma pop_bind_gas {F} key sh tail(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(DecCall key sh (strlit "stack_pop")[] tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\startup_stack x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros M Fr S Run;destruct(pop_bind_gas_reached _ s key sh tail s t ev rec rv (reached_root _ _) M Fr S Run)
as(x & z & Mx & St & B & A & _ & E);exists x,z;auto 7.
Qed.
Definition blobhash_tail:=match function_body guestFn_op_blobhash with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Example blobhash_suffix_neutral:checked_effects(effect_function neutral_stack_call 3)blobhash_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem blobhash_body_debit {F}(s t:state 64 F)ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_blobhash,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Stack Run.
change(evaluate(DecCall (strlit "iv")(Comb[One;One;One;One])(strlit "stack_pop")[] (charge_first(strlit "charge_gas")(n2w 3)blobhash_tail),s)=(Some(panSem.Return rv),t))in Run.
destruct(pop_bind_gas _ _ _ s t ev rec rv M Fr Stack Run)as(x & z & Mx & Sx & Before & After & Rest).
rewrite <-Before,<-After;exact(charged_return_body 3 (n2w 3)blobhash_tail x z ev rec rv blobhash_suffix_neutral Mx Fr Sx Rest).
Qed.

Theorem priced_nullary_event {F} f body (b:word 8) price (s t:state 64 F) fee ev rec:
routed_leaf(w2n b)=Some(nullary_leaf f) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(body,(FEMPTY,One)) ->
(forall (x u:state 64 F) rv,mapped x ->frame_record ev ->startup_stack x ev rec ->
evaluate(body,x)=(Some(panSem.Return rv),u) ->spendable u ev+fee<=spendable x ev) ->
mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+fee<=spendable s ev.
Proof.
intros Route Fn Pay M Fr St (pc & z & rv & _ & _ & _ & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Run.
unfold routed_leaf in Route;destruct(dispatch_route _ _)as[[cost [p|]]|]eqn:R;try discriminate Route;injection Route as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Run.
destruct(nullary_leaf_returns f body en z rv (proj1 M) Fn Run)as(v & u & Body & Mem & G).
specialize(Pay (set_locals FEMPTY(dec_clock en)) u v M Fr St Body);change(spendable(state_frame t)ev+fee<=spendable s ev);rewrite End.
change(spendable z ev+fee<=spendable s ev);unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite Mem;exact Pay.
Qed.

Example blobhash_route:routed_leaf 73=Some(nullary_leaf(strlit "op_blobhash")) /\
lookup_code guest_table(strlit "op_blobhash")(@nil(panSem.v 64))=Some(function_body guestFn_op_blobhash,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP guest_table(strlit "op_blobhash")=Some([],(function_body guestFn_op_blobhash,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem blobhash_event_debit {F}(s t:state 64 F)b price ev rec:
w2n b=73 ->mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;apply(priced_nullary_event (strlit "op_blobhash") (function_body guestFn_op_blobhash) b price s t 3 ev rec);[rewrite Byte;exact(proj1 blobhash_route)|exact(proj2 blobhash_route)|].
intros x u rv M Fr St Body;rewrite(blobhash_body_debit x u ev rec rv M Fr St Body);lia.
Qed.
End Qz1af1.

Module Qz1af2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qze72 Qze6f Qze93 Qz54 Qz55 Qz18 Qz1e Qz4f5 Qze1 Qz3 Qz5 Qzde Qz4a Qzd4 Qz2c2 Qz8b1 Qz4b7 Qz477 Qz473 Qze6a Qze68 Qze6b Qz1b0 Qz1 Qz173 Qz81 Qzec Qz1587 Qz158a Qz1589 Qz1590 Qz158c Qz158f Qz158e Qz158d Qz158b Qz1588 Qze4 Qz4f0 Qz2c Qz2ea Qz1a9 Qzf07 Qzf06 Qz197 Qz8c Qze71 Qz40 Qz149 Qz31e Qz2ed.
Import Qzef Qz157a Qz3d2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzed Qz1af0 Qz1aee Qz157c Qz1591 Qz1594 Qz3c3 Qz3b9 Qz1af1 Qzf09 Qz1bd.
Definition swap_gas_state {F} ev rec amount(s:state 64 F):=startup_stack s ev rec /\spendable s ev=amount.
Lemma swap_gas_data {F}(s t:state 64 F) ev rec amount:memory_globals t=memory_globals s ->
swap_gas_state ev rec amount s ->swap_gas_state ev rec amount t.
Proof. intros Eq (St & Bal);split;[exact(startup_stack_data s t ev rec Eq St)|].
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.

Lemma positioned_gas_call {F}(s t:state 64 F) ev rec amount a b i j sp r:
mapped s ->frame_record ev ->eval s a=Some(ValWord i) ->eval s b=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->swap_gas_state ev rec amount s ->evaluate(positioned_swap_call a b,s)=(r,t) ->
launch_flow r ->swap_gas_state ev rec amount t.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;unfold positioned_swap_call in E;
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|];apply(swap_gas_data u _ ev rec amount eq_refl).
destruct Live as((Ev & Cur & Empty & base & h & cap & fp & top & B & H & C & Size & Limit & Low & Gap & Rest) & Balance).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory en u ev i j sp base cap v M Fr Ev eq_refl eq_refl Height B Gap Size FitsI FitsJ Body)as(G & W).
assert(Slots:forall i,i<280 ->gas_cell u ev i=gas_cell s ev i).
{ intros k Hi;apply W;right;rewrite frame_slot_offset by(destruct Fr as(_ & Max & _);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
change(globals u=globals s)in G.
split;[unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact Ev|split;[exact Cur|split;[exact Empty|]]]|].
+ exists base,sp,cap,fp,top;rewrite !Slots by lia;rewrite G;auto 8.
+ unfold spendable,Qz3b9.cell_nat;rewrite !Slots by lia;exact Balance.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Qz491.evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Lemma swap_suffix_gas {F} (exchange:bool)(s t:state 64 F)ev rec v:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate((if exchange then exchange_read else swapn_read),s)=(Some(panSem.Return v),t) ->
spendable t ev=spendable s ev.
Proof.
intros M Fr St Body.
set(P:=@swap_gas_state F ev rec (spendable s ev)).
assert(Tail:forall stmt x y r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped x ->frame_record ev ->P x ->evaluate(stmt,x)=(r,y) ->launch_flow r ->P y).
{ intros stmt x y r In Mx Field (S & B) E Good.
assert(C:checked_effects(effect_function neutral_stack_call 1)stmt=true)by(destruct In as[<-|[<-|[<-|[]]]];reflexivity).
destruct(neutral_stack_phrase stmt x y ev rec 1 r C Mx Field S E Good)as(Sy & Eq);exact(conj Sy(eq_trans Eq B)). }
assert(Pt:P t).
{ destruct exchange.
all:first[refine(exchange_read_preserves ev rec P _ _ Tail _ s t _ M Fr (conj St eq_refl) Body Logic.I)|
refine(swapn_read_preserves ev rec P _ _ Tail _ s t _ M Fr (conj St eq_refl) Body Logic.I)].
all:first[exact(fun x (S:P x)=>proj1 S)|exact(fun x y=>swap_gas_data x y ev rec _)|exact(fun x y a b i j sp r=>positioned_gas_call x y ev rec _ a b i j sp r)]. }
exact(proj2 Pt).
Qed.

Theorem extended_swap_event_debit {F} exchange(s t:state 64 F)b price ev rec:
w2n b=extended_swap_byte exchange ->mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;destruct(extended_swap_route exchange)as((cost & R) & Fn).
apply(priced_nullary_event (extended_swap_name exchange)(extended_swap_body exchange) b price s t 3 ev rec);
[unfold routed_leaf;rewrite Byte,R;reflexivity|exact Fn|].
intros x u rv M Fr St Body.
assert(Run:evaluate(charge_first(strlit "charge_gas")(n2w 3)(if exchange then exchange_read else swapn_read),x)=(Some(panSem.Return rv),u))by(destruct exchange;exact Body).
pose proof(charged_tail_debit (n2w 3)_ x u ev rec rv (fun a z v=>swap_suffix_gas exchange a z ev rec v) M Fr St Run)as Eq.
change(spendable u ev+3=spendable x ev)in Eq;lia.
Qed.
End Qz1af2.

Module Qz1af3.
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
Import Qz81 Qze1 Qze3 Qz1e Qz3 Qz5 Qz23 Qz18 Qz17c Qz32a Qz8eb Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzce3 Qz1745 Qz152b Qz876 Qz8f3 Qz4f5 Qz31e Qz81 Qz165f Qz165e Qz2ef Qz473.
Definition ancestor_call_mark(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition before_ancestor f:=before_driver_init f &&negb(bool_decide(f=strlit "op_blockhash") || bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:
forallb(cut_entry tail_marker ancestor_call_mark before_ancestor)(functions guestAst)=true /\
before_cut tail_marker ancestor_call_mark before_ancestor Qz1e.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma ancestor_caller_bounds input ctxt s0 k site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
exists bs,FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Proof.
intros D start At Here;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:before_cut tail_marker ancestor_call_mark before_ancestor site=false).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(reached_cut _ _ _ (proj1 ancestor_after_init) _ _ _ _ C (proj2 ancestor_after_init) Bad At)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & B & _ & _ & Gap & Fit & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ (path_code _ _ C _ _ Reach)(proj2 block_pointer_after_init)From));exact B|change(w2n heap_limit)with scratchStart in Hi;lia].
Qed.
Theorem ancestor_call_scratch input ctxt s0 k x site args p ls rt r z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
Qz81.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros D start At Site Enter Run Good.
destruct(ancestor_caller_bounds input ctxt s0 k site args x D At Site)as(bs & B & Fit).
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(off & _ & Of & ->);set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- split;[exact(proj1(ancestor_return_frame en z bs off (n2w scratchStart) ret B Of ltac:(change(w2n(n2w scratchStart:word 64))with scratchStart;lia)Run))|].
intros a A;exact(proj2(ancestor_return_frame en z bs off a ret B Of ltac:(lia)Run)).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_track_ancestor_access) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
End Qz1af3.

Module Qz1af4.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Import SourceSemantics.
Import Qz121e Qz1ab8 Qz1a9f Qz1ae7 Qz11c7 Qz624 Qz625 Qz121d Qz165e Qzcf2 Qz491 Qz3ab Qz23 Qz450 Qz17c.
Inductive workspace_arithmetic:=divide_words | multiply_mod | add_mod | blob_price.
Definition arithmetic_kernel op:=function_body(match op with divide_words=>guestFn_u256_divmod|multiply_mod=>guestFn_u256_mulmod|add_mod=>guestFn_u256_addmod|blob_price=>guestFn_calculate_blob_gas_price end).
Definition arithmetic_head(p:prog 64):=match p with
|Seq (If _ (panLang.Return (panLang.RStruct _)) panLang.Skip) (DecCall _ _ name _ _)=>(bool_decide(name=strlit "u256_lt") || bool_decide(name=strlit "u256_add_carry"))
|Seq (If _ (panLang.Return (panLang.RStruct _)) panLang.Skip) (Dec _ _ (Op _ [Var Global key;_]) _)=>bool_decide(key=workspace_key)
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")
|_=>false end.
Example arithmetic_head_checked:digit_observer_checked arithmetic_head=true.
Proof. vm_compute;reflexivity. Qed.
Lemma arithmetic_head_marks wide:arithmetic_head(arithmetic_kernel wide)=true.
Proof. destruct wide;reflexivity. Qed.
Theorem initialized_arithmetic_scratch input ctxt s0 k wide s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->finish_or_error r ->
globals t=globals s /\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(reached_digit_workspace start s arithmetic_head _ M (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)
arithmetic_head_checked(arithmetic_head_marks wide) At)as(ws & _ & Ws & hp & _ & Fit & Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(full_globals_sound key _ (preserves_key_sound key 8)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t r C Run).
- intros a Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ assert(Fits:w2n ws+640<=w2n a)by(change(w2n heap_limit)with scratchStart in Hi;lia).
destruct wide;[exact(reached_arithmetic_word false start s t ws a rv M At Ws Fits Run)|exact(reached_arithmetic_word true start s t ws a rv M At Ws Fits Run)|exact(reached_addmod_word start s t ws a rv M At Ws Fits Run)|exact(blob_price_high_words start s t ws rv M At Ws Run a Fits)].
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t _ C Run).
Qed.
End Qz1af4.

Module Qz1af5.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Import SourceSemantics.
Import Qz1af3 Qz1af4 Qz1aeb Qz23 Qz450 Qz188a Qz189e Qz1ae8.
Definition workspace_function f:=if bool_decide(f=strlit "u256_divmod")then Some divide_words
else if bool_decide(f=strlit "u256_mulmod")then Some multiply_mod
else if bool_decide(f=strlit "u256_addmod")then Some add_mod else if bool_decide(f=strlit "calculate_blob_gas_price")then Some blob_price else None.
Definition workspace_call f:=bool_decide(f=strlit "track_ancestor_access") || match workspace_function f with Some _=>true|_=>false end.
Lemma workspace_lookup f op:workspace_function f=Some op ->
exists ps rt,FLOOKUP guest_table f=Some(ps,(arithmetic_kernel op,rt)).
Proof.
unfold workspace_function;repeat match goal with |-context[if bool_decide ?T then _ else _]=>destruct(bool_decide T)eqn:? end;try discriminate;
intro H;injection H as <-;match goal with E:bool_decide(_=_)=true |- _=>apply bool_decide_spec in E;subst f end;vm_compute;eauto.
Qed.
Theorem workspace_call_frame input ctxt s0 k root origin (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start root origin ->
(forall x z,globals z=globals x ->(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->P x ->P z) ->
forall site f args,workspace_call f=true ->calls_here site f args ->preserves_invocation root origin P site f args.
Proof.
intros D start Root Transfer site f args Selected Here x p ls rt r z At Prior Enter E Flow.
unfold workspace_call in Selected;apply orb_true_iff in Selected as[Ancestor|Selected].
{ apply bool_decide_spec in Ancestor;subst f;destruct(ancestor_call_scratch input ctxt s0 k x site args p ls rt r z D (reached_trans _ _ _ _ _ _ Root At)Here Enter E Flow)as(G & W);exact(Transfer x z G W Prior). }
destruct(workspace_function f)as[op|]eqn:Kind;[|discriminate].
destruct(workspace_lookup _ _ Kind)as(ps & sh & Fn).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Root At))as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Body:reached Qz1e.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter. }
destruct(initialized_arithmetic_scratch input ctxt s0 k op _ z r D Body E Flow)as(G & W).
exact(Transfer x z G W Prior).
Qed.
Definition arithmetic_bank_call f:=stack_effect f || workspace_call f.
Definition priced_arithmetic_byte op:=opcode_effect_check arithmetic_bank_call 5 op.
Example arithmetic_bank_bytes:forallb(fun n=>priced_arithmetic_byte(n2w n))[4;5;6;7;8;9;74;64]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem arithmetic_bank_dispatch input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start dispatcher s ->priced_arithmetic_byte op=true ->has_word s(strlit "op")op ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(dispatcher,s)=(r,z) ->finish_or_error r ->bank_words s z ev rec.
Proof.
intros D start At Check Arg Fr Gap Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x=>bank_words s x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(bank_words_data s x y ev rec Eq)).
refine(checked_opcode_effects dispatcher s P T arithmetic_bank_call _ Ms 5 op s z r Check Arg (reached_root _ _) (conj Live(fun _ _=>eq_refl)) Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- intros x body ls rt o y Visit (Placed & Seen) Entry Body Good0;split.
+ exact(executing_stack_writer dispatcher s ev rec Ms Fr site f args Eff Here x body ls rt o y Visit Placed Entry Body Good0).
+ intros a W;exact(proj2(stack_writer_cell dispatcher s ev rec a (memory s a) Ms Fr Gap (proj1 W) site f args Eff Here x body ls rt o y Visit (conj Placed(Seen a W)) Entry Body Good0)).
- exact(workspace_call_frame input ctxt s0 k dispatcher s P D At (fun x z=>scratch_frame_bank s x z ev rec Fr Gap) site f args Ws Here).
Qed.
End Qz1af5.

Module Qz1af6.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Import SourceSemantics.
Import Qz1af5 Qz1aeb Qz23 Qz450 Qz1aee Qz3c3 Qz3b9 Qz1af2 Qz1af0 Qz1af1 Qzed.
Definition workspace_suffix:=invariant_check (checked_effects(effect_function neutral_stack_call 2))(effect_function workspace_call 5).
Lemma workspace_suffix_gas input ctxt s0 k p s t ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start p s ->workspace_suffix p=true ->frame_record ev ->startup_stack s ev rec ->
evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros D start At Check Fr Live Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable s ev)).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(swap_gas_data x y _ _ _ Eq)).
assert(W:forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y).
{ intros x y G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x y ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x y ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(framed_invariant_check p s P T _ _ _ (checked_function_invocation p s P T workspace_call (workspace_call_frame input ctxt s0 k p s P D At W) Ms 5) Ms p Check s _ t (reached_root _ _) (conj Live eq_refl)Run I)).
intros q Ch x r y Visit (St & Bal) E Flow;destruct(neutral_stack_phrase q x y ev rec 2 r Ch(path_mapped _ _ _ _ Ms Visit)Fr St E Flow)as(A & B);split;[exact A|congruence].
Qed.

Definition pop_prefix(p:prog 64):option {ksq:varname*shape*prog 64 | p=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)}:=
match p as q return option {ksq|q=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)} with
|DecCall k sh f [] tail=>match decide(f=strlit "stack_pop")with
|left E=>Some(exist _ (k,sh,tail)(f_equal(fun name=>DecCall k sh name [] tail) E))|right _=>None end
|_=>None end.
Fixpoint workspace_charge_quote depth p:option(word 64):=match first_debit p with
|Some(exist _ (w,tail) _)=>if workspace_suffix tail then Some w else None
|None=>match depth,pop_prefix p with S n,Some(exist _ (_,tail) _)=>workspace_charge_quote n tail|_,_=>None end end.
Theorem workspace_charge_sound input ctxt s0 k depth:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall p s t v ev rec fee,reached Qz1e.entry_call start p s ->workspace_charge_quote depth p=Some fee ->
frame_record ev ->startup_stack s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev+w2n fee=spendable s ev.
Proof.
intros D start;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
induction depth as[|n IH];intros p s t v ev rec fee At Check Fr St Run;
pose proof(path_mapped _ _ _ _ M At)as Ms;cbn[workspace_charge_quote]in Check;
destruct(first_debit p)as[[[w tail]Shape]|]eqn:C;try discriminate Check.
1,2:destruct(workspace_suffix tail)eqn:Neutral;[|discriminate Check];injection Check as <-;subst p;
refine(charged_reached_debit _ start w tail s t ev rec v _ At Ms Fr St Run);
intros x u rv Reach _ Fm Sx E;exact(workspace_suffix_gas input ctxt s0 k tail x u ev rec rv D Reach Neutral Fm Sx E).
destruct(pop_prefix p)as[[[[key sh] tail] Shape]|];[|discriminate Check];subst p.
destruct(pop_bind_gas_reached _ start key sh tail s t ev rec v At Ms Fr St Run)as(x & z & Mx & Sx & Before & After & Reach & Body).
rewrite <-Before,<-After;exact(IH tail x z v ev rec fee Reach Check Fr Sx Body).
Qed.
End Qz1af6.

Module Qz1af7.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz1577 Qz1576 Qze93.
Import Qzf34 Qzf36.
Import SourceSemantics.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d Qz1aeb Qz189e Qz1aee Qz3c3 Qz3b9.
Import Qz1aef Qz479 Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af0 Qz1af1 Qz1ae8 Qz1b3 Qzed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.

Definition calldata_after_fee:=match function_body guestFn_op_calldataload with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.

Lemma calldata_after_rule input ctxt s0 k (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall u z r,mapped u ->P u ->evaluate(calldata_push_end,u)=(r,z) ->finish_or_error r ->P z) ->
preserves_phrase Qz1e.entry_call start P calldata_after_fee.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply preserves_decl;[exact Same|].
apply preserves_bound_call;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs & _ & Look & _);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(arithmetic_reader_sound 5 (strlit "sat_word") eq_refl vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) Run)|exact Px].
- change(preserves_phrase Qz1e.entry_call start P calldata_suffix).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(calldata_to_push input ctxt s0 k x y (Some o) D At Run Flow)as(u & z & Mu & Gu & Wu & Push & End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.

Import Qz1889 Qz188b Qz1893 Qz1892 Qz189e Qz60c Qzf35 Qze6a Qze68 Qz1af6.
Lemma banked_stack_invocation {F} root(start origin:state 64 F) ev rec site f args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>bank_words origin x ev rec)site f args.
Proof.
intros M Fr Gap Eff Here x body ls rt r y Visit (Placed & Seen) Entry Body Good;split.
- exact(executing_stack_writer root start ev rec M Fr site f args Eff Here x body ls rt r y Visit Placed Entry Body Good).
- intros a W;exact(proj2(stack_writer_cell root start ev rec a (memory origin a) M Fr Gap (proj1 W) site f args Eff Here x body ls rt r y Visit (conj Placed(Seen a W)) Entry Body Good)).
Qed.
Lemma calldata_bank_body input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase Qz1e.entry_call start(fun x=>bank_words origin x ev rec)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>bank_words origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1e.entry_call start P p).
{ intros p Ch. apply(bank_regions _ start origin ev rec (fun _=>false) 2 M Fr Gap ltac:(intros q H;discriminate H)).
apply checked_leaf_node;exact Ch. }
apply preserves_bound_call;[exact(fun s t=>bank_words_data origin s t ev rec)| |].
- apply(banked_stack_invocation _ start origin ev rec _ (strlit "stack_pop") [] M Fr Gap eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D (fun x y=>bank_words_data origin x y ev rec) (fun x y=>scratch_frame_bank origin x y ev rec Fr Gap) _).
intros u z r Mu Seen Push Good;apply(bank_regions _ u origin ev rec(fun _=>false)2 Mu Fr Gap ltac:(intros q H;discriminate H) calldata_push_end ltac:(apply checked_leaf_node;vm_compute;reflexivity) u r z(reached_root _ _) Seen Push).
* destruct r;exact Good ||contradiction.
Qed.

Lemma calldata_gas_body input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_op_calldataload)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_calldataload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=charge_first(strlit "charge_gas")(n2w 3)calldata_after_fee).
change(evaluate(DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(pop_bind_gas_reached _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(charged_reached_debit _ start (n2w 3) calldata_after_fee x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x1 x2 ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x1 x2 ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(calldata_after_rule input ctxt s0 k P D (fun x z=>swap_gas_data x z _ _ _) Scratch _ y _ u Reach (conj Sy eq_refl) End I)).
intros w last r Mw (Sw & Bal) Push Good;assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
destruct(neutral_stack_phrase calldata_push_end w last ev rec 2 r ltac:(vm_compute;reflexivity) Mw Fr Sw Push Flow)as(A & B);split;[exact A|congruence].
Qed.
End Qz1af7.

Module Qz1af8.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1ae8 Qz1582 Qzf33.
Import Qz1af5 Qz165f.
Lemma frame_call_banked {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->bank_words s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(grade & W).
destruct(frame_call_execution s t op grade (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
Theorem arithmetic_frame_banks input ctxt s0 k (s t:state 64 HostMemory.HostMemory)ev rec (op:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->priced_arithmetic_byte op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros D start Root GoodOp Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t op (proj1 M) Root Fetch Call)as Reach.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;exact(arithmetic_bank_dispatch input ctxt s0 k en z ev rec op r D Reach GoodOp eq_refl Fr Gap Live Run Good). }
exact(frame_call_banked s t ev rec op Fetch M Fr Gap Action Call).
Qed.
End Qz1af8.

Module Qz1af9.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.

Import Qz1a9 Qz1ae Qzf0.
Import Qz1af Qz54 Qz64.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz1b9.
Lemma cleanup_actual_cost {F}(s t:state 64 F) k other:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t other ->cleanup_step s t k.
Proof.
intros C E W (w & end_ & cost & Selected & Yes & _).
destruct(scoped_step_work _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body B)as(mid & j & h & Sel & J & Finish & H & ->).
change(evaluate(frame_step_select,before_selection s)=(None,mid))in Sel.
rewrite Sel in Selected;injection Selected as <-.
destruct(frame_step_selection _ _ _ Sel J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Sel|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done(frame_call_state(before_selection s)pc)u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Yes with has_word ?last _ _=>assert(Dl:has_word last(strlit "done")(n2w 0))end.
{ unfold leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold has_word in Yes,Dl;rewrite Dl in Yes;discriminate Yes.
Qed.
End Qz1af9.

Module Qz1afa.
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
Import Qz9d Qz9c Qz3 Qz67 Qz1 Qz4a Qz8f Qzde Qz40 Qz5 Qz18 Qza1 Qz8c Qz50 Qz51 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzc Qz10 Qz17d Qz4d Qz184 Qzd4 Qz68 Qz185 Qz190 Qz191 Qz1a7 Qz18f Qz149.
Import Qz1a8 Qz2c Qz167 Qz18d Qz11.

Import Qz1a9 Qz1ae Qzf0.
Import Qz1af Qz54.
Import Qz1b0 Qz1b2 Qz1c.
Import Qz1b3 Qz469.
Import Qz46f Qz81 Qze3 Qz64 Qz150.
Import Qz470.
Import Qz1af9 Qz1b9.
Lemma reached_iteration_dispatch {F} root(start s t:state 64 F) k pc:
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
eval s(gas_load(strlit "ev")0)=Some pc ->
reached root start frame_dispatch_call(frame_call_state(before_selection s)pc).
Proof.
intros C At Run Work Other Pc;pose proof Run as E.
destruct(step_decl_path _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left)as[(D & Data)|(p & u & P0 & Path & Call & End)].
- exfalso;apply Other;destruct(source_work_total statement_steps frame_finish_select mid)as(j & Cost).
apply(cleanup_actual_cost s _ k (12+j) C Run Work).
exists mid,fin,j;split;[exact Left|split;[exact D|split;[exact Data|split;[exact Right|split;[exact Cost|split;[reflexivity|auto]]]]]].
- change(eval s(gas_load(strlit "ev")0)=Some p)in P0;rewrite Pc in P0;injection P0 as <-;exact Path.
Qed.
End Qz1afa.

Module Qz1afb.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qze93 Qz1576.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Import SourceSemantics.
Import Qz1af6 Qz1af5 Qz1afa Qz1b9 Qz1bd Qz1b0 Qz1aed Qz3c3 Qz3b9 Qzec Qzed Qz157e Qz74d Qz476 Qz165f Qz1595 Qz450 Qz23 Qza1 Qz8f.
Definition arithmetic_decl(n:N):=match n with 4=>guestFn_op_div|5=>guestFn_op_sdiv|6=>guestFn_op_mod|7=>guestFn_op_smod|8=>guestFn_op_addmod|64=>guestFn_op_blockhash|74=>guestFn_op_blobbasefee|_=>guestFn_op_mulmod end.
Definition arithmetic_name(n:N):=strlit(match n with 4=>"op_div"|5=>"op_sdiv"|6=>"op_mod"|7=>"op_smod"|8=>"op_addmod"|64=>"op_blockhash"|74=>"op_blobbasefee"|_=>"op_mulmod" end).
Definition arithmetic_fee(n:N):word 64:=if n<=?7 then n2w 5 else if n=?74 then n2w 2 else if n=?64 then n2w 20 else n2w 8.
Lemma arithmetic_byte_checked n:In n [4;5;6;7;8;9;74;64] ->
(exists cost,dispatch_route(n2w n)dispatcher=Some(cost,Some(nullary_leaf(arithmetic_name n)))) /\
FLOOKUP guest_table(arithmetic_name n)=Some([],(function_body(arithmetic_decl n),One)) /\
workspace_charge_quote 3(function_body(arithmetic_decl n))=Some(arithmetic_fee n) /\ 1<=w2n(arithmetic_fee n).
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]. all:split;[vm_compute;eexists;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity || discriminate]].
Qed.

Lemma reached_nullary_return {F} root(start s t:state 64 F) f body rv:
code s=guest_table ->FLOOKUP guest_table f=Some([],(body,One)) ->reached root start(nullary_leaf f)s ->
evaluate(nullary_leaf f,s)=(Some(panSem.Return rv),t) ->
reached root start body(set_locals FEMPTY(dec_clock s)).
Proof.
intros C Fn At Run;pose proof(nullary_lookup _ _ Fn)as L.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (panLang.Call(Some(None,None)) f [])eq_refl)Run)as(u & Call & _).
exact(normal_call_has_clock _ _ _ s u Call). }
eapply reached_child;[exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))|].
assert(Enter:Qz81.entry_call s f [] body FEMPTY One)by(exists [];split;[reflexivity|rewrite C;auto]).
exact(called_run _ _ _ _ _ _ _ Enter).
Qed.

Lemma initialized_nullary_debit input ctxt s0 k (b:word 8) price s t j ev rec f p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
(exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(p,One)) ->
(forall x u rv,reached Qz1e.entry_call start p x ->mapped x ->startup_stack x ev rec ->
evaluate(p,x)=(Some(panSem.Return rv),u) ->spendable u ev+1<=spendable x ev) ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other (cost & R) Fn Pay Fr St (pc & z & rv & Pc & Fetch & Grade & Body & End).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reached_iteration_dispatch _ start s t j pc (proj1 Ms) At Run Work Other Pc)as Caller.
destruct(frame_iteration_split s t j (proj1 Ms) Run Work)as[Clean|(pc2 & u & byte & h & P0 & B0 & Call & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-;set(a:=frame_call_state(before_selection s)pc)in *;set(en:=dispatch_entry a(w2w b))in *.
pose proof(reached_dispatch_entry _ start a u (w2w b)(proj1 Ms) Caller Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(reached_nullary_return _ start en z _ _ rv (proj1 Ms) Fn Leaf Body)as Inner.
destruct(nullary_leaf_returns _ _ en z rv (proj1 Ms) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(Pay _ last v Inner Ms St E)as Debit.
change(spendable(state_frame t)ev+1<=spendable s ev);rewrite End;change(spendable z ev+1<=spendable s ev).
unfold spendable,Qz3b9.cell_nat,gas_cell;rewrite Mem;exact Debit.
Qed.
Theorem reached_arithmetic_gas input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
In(w2n b)[4;5;6;7;8;9;74;64] ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Member Fr.
destruct(arithmetic_byte_checked _ Member)as(Route & Fn & Quote & Pos).
apply(initialized_nullary_debit input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other Route Fn);[|exact Fr].
intros x u rv Inner M St E;pose proof(workspace_charge_sound input ctxt s0 k 3 D _ x u rv ev rec _ Inner Quote Fr St E);lia.
Qed.
End Qz1afb.

Module Qz1afc.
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
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.

Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1ae8 Qz1582 Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af7 Qz1af8 Qz1afb Qzed Qz1595 Qz476 Qz3c3.
Example calldata_nullary_route:
(exists cost,dispatch_route(n2w 53)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))) /\
FLOOKUP guest_table(strlit "op_calldataload")=Some([],(function_body guestFn_op_calldataload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Lemma nullary_leaf_clock {F}(s t:state 64 F) f r:evaluate(nullary_leaf f,s)=(r,t) ->finish_or_error r ->clock s<>0.
Proof.
intros Run Good Zero;unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code(code s)f [])as[[p [ls sh]]|]in Run;[rewrite Zero in Run|];injection Run as <- <-;contradiction.
Qed.

Import Qz479.
Theorem initialized_nullary_bank input ctxt s0 k s t ev rec (op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase Qz1e.entry_call start(fun x=>bank_words s x ev rec)body ->
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start (cost & R) Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _ (proj1 M) Root Fetch Call)as Dispatch.
apply(frame_call_banked s t ev rec op Fetch M Fr Gap);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz81.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite (proj1 (M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached Qz1e.entry_call start body (set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r (ex_intro _ cost R) Lookup eq_refl M (fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside (conj Live(fun _ _=>eq_refl)) Body);destruct o;exact Flow ||contradiction.
Qed.
Theorem calldata_frame_bank input ctxt s0 k s t ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start;destruct calldata_nullary_route as(R & Fn).
intros Site Fetch M Fr Gap;exact(initialized_nullary_bank input ctxt s0 k s t ev rec _ _ _ D R Fn (calldata_bank_body input ctxt s0 k s ev rec D Fr Gap) Site Fetch M Fr Gap).
Qed.
Theorem reached_calldata_gas input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
w2n b=53 ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct calldata_nullary_route as(Route & Fn).
assert(R:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))).
{ change(w2w b:word 64)with (n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(initialized_nullary_debit input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(calldata_gas_body input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End Qz1afc.

Module Qz1afd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd ProtectedGlobal Qz17a Qz4f Qze3.
Import Qzdde.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4 Qz4a.
Import Qze67 Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2c2 Qze65 Qz477 Qz55.
Import Qze72 Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882.
Import Qz3ca Qz3be Qz4b6.
Import Qz4bd Qzf24 Qze6e Qzf23 Qze6d Qz4c4.
Import Qz1895 Qz1897 Qz188e Qz1372 Qze6f Qz4b7.
Import Qze92.
Import Qzf02.
Import Qzf44 Qzf43.
Import Qz3de Qz50 Qz3e4 Qz8b4 Qz704 Qz4e8 Qz3d2.

Import Qz1883 Qz1885.
Import Qz466 Qz3b9 Qz2ec Qz1890 Qz1892.
Import Qz1898 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import Qz157c Qz157e.
Import Qz1591 Qz1582 Qz491 Qz48e Qz1593.
Import Qz189d Qz1587.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz1596 Qz1597.
Import Qz1889 Qz1881 Qz6f5.
Import Qz1893 Qz188b Qz188f.
Import Qz9d Qz18 Qz670 Qz188c Qz136f Qz1867 Qz1374 Qz3ab Qz159.
Import Qz7 Qzed Qz74d Qz74e Qz757 Qz17c Qze93 Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9 Qz1b0 Qz1894.
Import Qz188a Qze6a Qz1594 Qz189e Qz189b.
Import Qz1899 Qz2ee Qz3c8 Qze63 Qz3c9 Qz1a9 Qzc Qz10 Qzf2e.
Import Qz189f Qz18a0 Qz189c Qz1982 Qz1981 Qz1377 Qz1376.
Open Scope N_scope.

Definition xinvQ {F}(Q:word 64->N->Prop)(ev rec:word 64) tail l (x:state 64 F):=xinv ev rec tail l x /\segQ Q x ev.

Lemma segQ_mem {F}(Q:word 64->N->Prop)(x y:state 64 F) ev:memory y=memory x ->segQ Q x ev ->segQ Q y ev.
Proof.
intros Mem Sq b len(tab & keys & nodes & ord & cap & T & K & N & O & C & R);apply Sq.
unfold gas_cell in *;rewrite Mem in T,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold gas_cell;auto 10.
Qed.

Lemma xinvQ_data {F}(Q:word 64->N->Prop)(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->xinvQ Q ev rec tail l x ->xinvQ Q ev rec tail l y.
Proof. intros N D A(X & S);exact(conj(xinv_data x y root stack ev rec tail l N D A X)(segQ_mem Q x y ev(f_equal fst D)S)). Qed.

(* segQ moves along any step keeping the active handle and the five table-header words. *)
Lemma segQ_five {F}(Q:word 64->N->Prop)(s t:state 64 F) ev tab:
gas_cell s ev 136=panSem.Word tab ->memory t(ev+n2w 136)%w=memory s(ev+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->segQ Q s ev ->segQ Q t ev.
Proof. intros T K Kh Sq b len R;exact(Sq b len(relocated_back_five s t ev tab b len T K Kh R)). Qed.

(* A step keeping every scratch word keeps segQ, given the active full packet. *)
Lemma segQ_scratch {F}(Q:word 64->N->Prop)(s t:state 64 F) ev rec:
full_packet s ev rec ->frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->segQ Q s ev ->segQ Q t ev.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & T & _ &(O1 & O2 & O3 & O4 & O5) & _)Fr Keep.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
apply(segQ_five Q s t ev tab T).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Keep;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);nia.
Qed.

Lemma xinv_phraseQ {F}(Q:word 64->N->Prop)stmt(x y:state 64 F) root stack ev rec tail l fuel rr:
nested_frames root stack ((ev,rec)::tail) ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
xinvQ Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->launch_flow rr ->xinvQ Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx & Sq) E Good;split;[exact(xinv_phrase stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
exact(proj2(stack_phrase_packetQ Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtQ {F}(Q:word 64->N->Prop)(z t:state 64 F) root stack ev rec tail l exn:
mapped z ->nested_frames root stack ((ev,rec)::tail) ->xinvQ Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(frame_error_call,z)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Mz N(Lz & Sq) Er Handler;split;[exact(xinv_caught z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(caught_handler_body z t exn (proj1 Mz) Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as(Sz & Pz & _ & _).
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Sz)as Rlow.
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
destruct(exception_keeps_packetQ Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_ & Su).
exact(segQ_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live & Sq) Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(executing_stack_floor s ev rec Ls)as Low.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n heap_limit)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:pair_packet s p q)by(destruct In as[E|In];[injection E as <- <-;exact(full_pair s ev rec Act)|exact(full_pair s p q(Tl p q In))]).
destruct(reserved_allocated s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(packet_state_frame s u root stack ev rec tail hp N Ps Hp (mapped_addrs s u M Mu)).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold gas_cell;rewrite Fk by lia;exact L88. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
assert(Squ:segQ Q u ev)by exact(segQ_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseQ Q immediate_push_end u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvQ_data Q z t root stack ev rec tail l N (eq_trans End Last));[|exact Lz].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Tail Mu)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phraseQ Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Good).
- pose proof(xinv_phraseQ Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixQ Q u t root stack ev rec tail l hp nbytes r (mapped_preserved _ _ _ _ E M) N (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchQ {F}(Q:word 64->N->Prop) b (s t:state 64 F) root stack ev rec tail l hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(xinv_immediate_bodyQ Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvQ_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Body M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchQ Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phraseQ Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import Qz1897 Qz157c.
Theorem swap_dispatch_packetQ {F}(Q:word 64->N->Prop) b(s t:state 64 F) root stack ev rec tail l r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvQ Q ev rec tail l x).
change(P t).
refine(swap_dispatch_invariant_mem ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvQ_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx & _) & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx & Px & Plx & Lx) & Sq) E.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py & Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+ unfold gas_cell in *;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetQ Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsQ {F}(Q:word 64->N->Prop)(x y:state 64 F) root stack ev rec tail l i j sp rv:
nested_frames root stack ((ev,rec)::tail) ->mapped x ->has_word x(strlit "i")i ->has_word x(strlit "j")j ->
gas_cell x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l x ->
evaluate(function_body guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvQ Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0 & Sq) E;split;[exact(xinv_positions x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx & Px & Plx & Lx).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack ((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvQ Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
xinvQ Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinvQ_data Q u(set_locals(locals s)u) root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsQ Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Theorem extended_swap_packetQ {F}(Q:word 64->N->Prop) exchange(s t:state 64 F) root stack ev rec tail l:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch_mem en z _ _ _ (xinvQ Q ev rec tail l) r Route Look eq_refl M
(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinvQ Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(op_exchange_preserves_mem ev rec (xinvQ Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)|
refine(op_swapn_preserves_mem ev rec (xinvQ Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x (w:xinvQ Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedQ Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

(* Every placed (extended bank) opcode keeps xinvQ. *)
Theorem xinv_extended_bank_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packetQ Q false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packetQ Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetQ Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byteQ Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(xinv_static_byteQ Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qz1afd.

Module Qz1afe.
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
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qze93 Qz1578 Qz157b Qz4f Qz159 Qze68.
Import Qz1580 Qz1582 Qz1585 Qz1594.
Import Qze70 Qz8c Qz157d Qz1595 Qz159f Qz15a0.
Import Qz15ac.
Import Qzf0d Qz15af Qz1981 Qz15b0 Qzddd Qz1576 Qz1a9.

(* The runtime tables of C across a priced placed opcode dispatch: keys kept and every word below the heap pointer kept. *)
Lemma placed_runtime {F}(a out:state 64 F) ev rec(op:word 8) bs tx msg fence first owns:
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
evaluate(frame_dispatch_call,a)=(None,out) ->
runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k).
Proof.
intros Test Fetch Ma Fr Low Gap St Body Rt.
pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
destruct(priced_dispatch_footprint a out ev rec h op Test Fetch Ma Fr Low Gap St H Hi Body)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(Kh:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr"))by(apply K;vm_compute;tauto).
split;[|exact K].
apply(reserved_tables_across_older_frame a out bs tx msg fence first h h owns Rt H);
[unfold heap_ptr_at in *;rewrite Kh;exact H|exact Ah|lia|apply K;vm_compute;tauto|apply K;vm_compute;tauto|exact Dom|exact Be|exact W].
Qed.

(* C across any step that keeps the runtime tables and, for every listed frame, its +136 handle and the five table-header words. *)



Import Qz189e Qz1594 Qzf2e Qz1afd Qz1982 Qz189f Qz188b Qz188f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qzf0a Qz1899 Qz188a Qz1377.
Lemma bank_priced(op:word 8):extended_bank_byte(w2n op)=true ->priced_stack_opcode op.
Proof.
intros C;unfold priced_stack_opcode;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;right;right;right;right;right;
[exists false|exists true];exact A.
- unfold swap_byte_check in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;left;lia.
+ unfold placed_byte_check in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

(* C across a placed (extended bank) opcode dispatch on the active frame. *)
Theorem placed_reserved {F}(a out:state 64 F) root stack ev rec tail l hp(op:word 8) bs tx msg fence first:
extended_bank_byte(w2n op)=true ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Check Fetch M N Hp Hi Live Call(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(placed_runtime a out ev rec op bs tx msg fence first owns(or_introl(bank_priced op Check))Fetch M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
assert(Fetch':eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by exact Fetch.
destruct(xinv_extended_bank_byteQ(relocated_segment a ev)a out root stack ev rec tail l hp(w2n op)Check Fetch' M N Hp Hi
(conj Live(fun b len R=>R))Call)as(_ & SqOut).
destruct(extended_bank_byte_frame a out ev rec hp(w2n op)Check Fetch' M Fe Low Gap Hp Hi Sx Call)as(_ & Obs).
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r;exact(Res ev rec(or_introl eq_refl)b len(SqOut b len Seg)).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
pose proof(full_pair a p r(Tl p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
{ intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End Qz1afe.

Module Qz1aff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze71.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz4f9 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157d Qz157f Qz1577 Qz1576.
Import Qz189e Qzf31 Qz4f5 Qz6f8.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz3de Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz466 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz5f7 Qz5d5 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63 Qz1b4.
Import SourceSemantics.
Import Qz157c Qz157e.
Import Qz189b Qz1594 Qz1591 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189e Qz1582 Qzf33.
Import Qzf21 Qzf22 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz1596 Qz1597 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1881 Qz1882 Qz1885.
Import Qz3ca Qz3be Qz4b6 Qz3b9 Qz2ec Qz3d2.
Import Qz4bd Qz188b Qz1889 Qzf24 Qze6e Qzf23 Qze6d Qz4c4.
Import Qz188c Qz1894 Qz188e Qz1376 Qz136f Qz1377 Qz1867 Qz136c Qz1374 Qz1577 Qz1576 Qzdde Qze6c Qz1369 Qz1372.
Import Qz1ae8 Qz1ae9 Qz1895.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

(* One classified cell kept from a reference value along with the stack words and bank apartness. *)
Definition cellP {F}(x:state 64 F)(ev rec a:word 64) v:=executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=v.
Lemma cellP_data {F}(x y:state 64 F) ev rec a v:memory_globals y=memory_globals x ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Eq((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0076.Qz1885.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem].
Qed.

Theorem phrase_cell {F}stmt(s t:state 64 F)ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Cls Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
exact(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(packet_stack_writer stmt s ev rec a v M Fr Gap Cls) M fuel) M stmt Check s r t (reached_root _ _) Live Run Flow).
Qed.

Import Qz50.
(* A word store changes only its target address (whether or not it succeeds). *)
Lemma store_word_other {F}(s t:state 64 F) a e addr r:
eval s a=Some(ValWord addr) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Store a e,s)=(r,t) ->
forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A Width E x N.
destruct(eval s e)as[v|]eqn:V.
- destruct(Width v eq_refl)as(w & ->).
destruct r as[r|];[|exact(proj2(proj2(stored_word s t a e addr w A V E))x N)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
lazymatch type of E with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)in E end;
first[discriminate E|injection E as _ <-;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity.
Qed.

(* The jump body keeps a classified cell outside the pc word. *)
Theorem jump_body_cell {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->a<>(ev+n2w 0)%w ->
cellP s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Ba & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fields in Bb,Cc by lia;exact(Ba base cap Bb Cc).
* rewrite(store_word_other x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;exact(phrase_cell q x y ev rec 2 res a v Old(path_mapped _ _ _ _ M At)Fr Gap Cls L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(cellP_data x z ev rec a v Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(packet_stack_writer(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Import Qze63 Qz3c9 Qz1312 Qz188a.
(* A classified cell outside the pc word and the handler fields is kept across a jump dispatch (normal or caught). *)
Theorem jump_frame_cell {F} conditional(s t:state 64 F)ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->kept_class ev rec a ->a<>(ev+n2w 0)%w ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_body_cell conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz188e Qz1376 Qz188c Qz1375 Qz1374 Qz1377 Qz1899 Qze6f.
(* C across a JUMP/JUMPI dispatch on the active frame. *)
Theorem jump_reserved {F} conditional(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Call(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(placed_runtime a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
(* classification of the five active cells *)
assert(Cell:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->
kept_class ev rec x /\x<>(ev+n2w 0)%w /\handler_outside ev rec x /\bank_apart a ev x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
split;[split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition]|split;[apply Ne;cbn;tauto|split]].
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X;destruct(Cell x X)as(K & O & Hd & Ba).
exact(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap K O Hd(conj(Sx)(conj Ba eq_refl))Call). }
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

(* Generic lift: runtime tables preserved, observed words kept, and every classified active scratch cell kept give C. *)
Theorem active_cells_reserved {F}(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns) ->
observed_equal a out ev rec ->
(forall x,scratchStart<=w2n x ->kept_class ev rec x ->x<>(ev+n2w 0)%w ->handler_outside ev rec x ->
bank_apart a ev x ->memory out x=memory a x) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

(* Bank placement and the log header handle across jumps. *)
Definition placeP {F}(x:state 64 F)(ev rec l:word 64):=executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.
Lemma placeP_data {F}(x y:state 64 F) ev rec l:memory_globals y=memory_globals x ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Eq((Stack & Bank & Record) & Pl & L88);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0076.Qz1885.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Pl base cap Bb Cc)|unfold gas_cell in *;now rewrite Mem].
Qed.

Theorem jump_body_place {F} conditional(s t:state 64 F)ev rec l r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->placeP t ev rec l.
Proof.
intros M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Ne0:forall i,0<i<=232 ->(ev+n2w i)%w<>(ev+n2w 0)%w)by(intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Pl & L88);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fk:forall i,0<i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i I;unfold gas_cell;exact(store_word_other x y _ _ _ res A Width E _(Ne0 i I))).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fk in Bb,Cc by lia;exact(Pl base cap Bb Cc).
* rewrite Fk by lia;exact L88.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof L as(W & Pl & L88).
split;[exact(executing_stack_phrase q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(stack_phrase_placement q x y ev rec l 2 res Old Mx Fr Gap W Pl L88 E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(placeP_data x z ev rec l Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(placement_stack_writer(jump_body conditional)s ev rec l M Fr Gap)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Theorem jump_frame_place {F} conditional(s t:state 64 F)ev rec l:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r Route Look eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_body_place conditional(set_locals FEMPTY(dec_clock en))u ev rec l o M Fr Gap Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import Qz1372 Qz189c Qz136f Qz1375.
(* The packet invariant across a JUMP/JUMPI dispatch on the active frame. *)
Theorem jump_xinv {F} conditional(a out:state 64 F) root stack ev rec tail l:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(jump_frame_place conditional a out ev rec l Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
(* every cell below ev or at +88/+136, or at least ev+280, outside the pc and handler fields *)
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(active_cell_shape a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(reserved_allocated a p q b len x(full_pair a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
Qed.
End Qz1aff.
