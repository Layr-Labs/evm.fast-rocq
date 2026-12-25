From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0004 ProofBatch0005 ProofBatch0001 ProofBatch0019 ProofBatch0008 ProofBatch0006 ProofBatch0009 ProofBatch0010 ProofBatch0012 ProofBatch0016 ProofBatch0015 ProofBatch0011 ProofBatch0017 ProofBatch0014 ProofBatch0007 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz280.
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
Import Qzac Qzb1 Qzad Qza7 Qz65 Qz66 Qz60 Qza8 Qz28 Qz61 Qz1c Qz73.
Import Qz27f Qzb2 Qz20 Qz21 Qz38 Qz96 Qz55 Qz56 Qz9f Qz51.
Definition ordered_init_prices := fold_left add_nested init_dependencies
(witness_steps |+ (strlit "_decode_witness_node_body",ordered_witness_ticks)).
Definition ordered_function_ticks f := match FLOOKUP ordered_init_prices f with Some n=>n | None=>0 end.

Lemma ordered_body_price {F} : @arena_callee F (strlit "_decode_witness_node_body") ordered_witness_ticks.
Proof.
apply (arena_lookup _ [(strlit "db",One);(strlit "p",One);(strlit "n",One)] (function_body guestFn__decode_witness_node_body) One);[vm_compute;reflexivity|].
intros s r t M A E Nt;destruct (A eq_refl) as (hp & fp & sp & P & O).
refine (declaration_entry_budget _ _ _ _ r t E Nt).
eapply after_declarations_mono;[|exact (ordered_witness_entry s hp fp sp M P O)].
intros u Scan res z Run Good.
change (evaluate(Seq witness_scan (panLang.Return (Var Local (strlit "result"))),u)=(res,z)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(witness_scan,u)) as [[exit|] v] eqn:Loop;[injection Run as <- <-;exact (Scan _ _ Loop Good)|].
pose proof (Scan _ _ Loop ltac:(discriminate)) as Price;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _);[destruct (_<=?_)|];injection Run as <- <-;exact Price.
Qed.
Lemma mark_framed {F} : @frame_call F (strlit "scratch_mark").
Proof. eapply frame_entry;[exact mark_lookup|];apply frame_read;apply (read_only_sound _ no_reads_sound);reflexivity. Qed.

Lemma allocate_world_state {F} (s t:state 64 F) :
mapped s -> guest_arenas s -> evaluate(panLang.Call (Some(Some(Global,strlit "ws"),None)) (strlit "alloc") [panLang.Const(n2w 40)],s)=(None,t) -> guest_arenas t.
Proof.
intros M (hp & fp & sp & Ptr & O) E;rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP] in E.
rewrite (proj1 M) in E;cbn [option.OPTION_BIND] in E;match type of E with context[lookup_code ?tab ?fn ?args]=>destruct (lookup_code tab fn args) as [[pc [ls sh]]|] eqn:L end;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[injection E as <-|discriminate E].
destruct (alloc_array_call _ _ _ _ (dec_clock s) z hp fp sp _ (proj1 M) Ptr O L B) as (-> & _ & P & Ord & _).
exists (heap_next hp (n2w 40)),fp,sp;split;[|exact Ord];unfold arena_pointers;cbn [set_kvar set_global set_globals set_locals globals];rewrite !FLOOKUP_UPDATE;exact P.
Qed.
Lemma store_arenas {F} a e (s t:state 64 F) : mapped s -> guest_arenas s ->
evaluate(panLang.Store a e,s)=(None,t) -> guest_arenas t.
Proof. intros _ (hp & fp & sp & P & O) E;destruct (store_keeps_bindings _ _ _ _ E) as [_ G];exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact P|exact O]. Qed.
Lemma guard_arenas {F} g yes (s t:state 64 F) :
(forall (a b:state 64 F),code a=guest_table -> evaluate(yes,a)<>(None,b)) ->
mapped s -> guest_arenas s -> evaluate(If g yes panLang.Skip,s)=(None,t) -> guest_arenas t.
Proof. intros No M A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval s g) as [[[w]| | ]|];try discriminate E.
destruct (negb _);[exfalso;exact (No s t (proj1 M) E)|rewrite evaluate_eqn in E;injection E as <-;exact A]. Qed.

Lemma same_arena_price {F} f m n : @arena_callee F f m -> m=n -> @arena_callee F f n.
Proof. intros B <-;exact B. Qed.
Ltac ordinary_witness_price :=
match goal with |- @terminating_budget ?F ?p ?n =>
let price := eval vm_compute in (nested_quote witness_steps p) in
lazymatch price with Some ?m => eapply (nested_quote_sound witness_steps (@witness_steps_sound F) p m);vm_compute;reflexivity end end.
Ltac ordinary_witness_call :=
match goal with |- @arena_callee ?F ?f ?n =>
let price := eval vm_compute in (FLOOKUP witness_steps f) in
lazymatch price with Some ?m => apply ordinary_callee;exact (witness_steps_sound f m ltac:(vm_compute;reflexivity)) end end.
Ltac keep_prefix :=
first [apply allocate_world_state|apply store_arenas|apply guard_arenas;intros a b C;
first [exact (fun E=>mpt_fail_cannot_finish a b _ None C E I)|apply ends_path_sound;reflexivity]].
Ltac wrapper_price inner :=
first [apply ordinary_budget;ordinary_witness_price
|eapply scoped_decl;wrapper_price inner
|eapply (scoped_caught _ _ _ _ _ _ _ _);[exact inner|ordinary_witness_price]
|eapply (scoped_bind false);[exact inner|apply ordinary_budget;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply (scoped_bind true);[ordinary_witness_call|wrapper_price inner|intros _;first [apply mark_framed|apply memeq_frame|apply database_lookup_frame]]
|eapply (scoped_seq false);[wrapper_price inner|apply ordinary_budget;ordinary_witness_price|intros Bad;discriminate Bad]
|eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price|wrapper_price inner|intros _ s0 t0;keep_prefix]].
Ltac price_wrapper d params result inner :=
eapply same_arena_price;[apply (arena_lookup _ params (function_body d) result);[vm_compute;reflexivity|unfold function_body;cbn [d body];wrapper_price inner]|vm_compute;reflexivity].

Theorem ordered_mpt_price {F} : @arena_callee F (strlit "_decode_witness_node_mpt") (ordered_function_ticks (strlit "_decode_witness_node_mpt")).
Proof. price_wrapper guestFn__decode_witness_node_mpt [(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)] One (@ordered_body_price F). Qed.
Theorem ordered_node_price {F} : @arena_callee F (strlit "_decode_witness_node") (ordered_function_ticks (strlit "_decode_witness_node")).
Proof. price_wrapper guestFn__decode_witness_node [(strlit "db",One);(strlit "p",One);(strlit "n",One)] One (@ordered_mpt_price F). Qed.
Theorem ordered_trie_price {F} : @arena_callee F (strlit "decode_witness_to_mpt") (ordered_function_ticks (strlit "decode_witness_to_mpt")).
Proof.
eapply same_arena_price.
2: shelve.
apply (arena_lookup _ [(strlit "db",One);(strlit "root_hash",One)] (function_body guestFn_decode_witness_to_mpt) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_decode_witness_to_mpt body].
eapply (scoped_bind true);[ordinary_witness_call| |intros _;apply memeq_frame].
eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply (scoped_bind true);[ordinary_witness_call| |intros _;apply database_lookup_frame].
eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix].
eapply (scoped_bind false).
- exact (@ordered_node_price F).
- apply ordinary_budget. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
Theorem ordered_state_init_price {F} : @arena_callee F (strlit "state_init") (ordered_function_ticks (strlit "state_init")).
Proof.
eapply same_arena_price.
2: shelve.
apply (arena_lookup _ [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] (function_body guestFn_state_init) One);[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_state_init body].
do 4 (eapply (scoped_seq true);[apply ordinary_budget;ordinary_witness_price| |intros _ s0 t0;keep_prefix]).
eapply (scoped_bind false).
- exact (@ordered_trie_price F).
- apply ordinary_budget. ordinary_witness_price.
- intros Bad;discriminate Bad.
Unshelve. vm_compute;reflexivity.
Qed.
End Qz280.

Module Qz281.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qzc8 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz81 Qz219 Qz204 Qz221.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz207 Qz222 Qz223 Qz277 Qz227 Qz226 Qz1e Qz23 Qz218 Qz208.
Import Qz278 Qz27e.
Import Qz280 Qz63 Qz27f Qz206.
Import list.
Definition init_segment_work:=segment_price (function_body guestFn_state_init)
(ordered_function_ticks(strlit "state_init")).
Lemma reached_state_init_price {F} root (start:state 64 F):
(forall s,reached root start (function_body guestFn_state_init) s -> mapped s -> guest_arenas s) ->
reached_budget root start (function_body guestFn_state_init) init_segment_work.
Proof.
intros Layout s r t k R M E Nt W.
pose proof (proj1 attempt_decls) as D.
set(args:=[(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)]).
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table(strlit "state_init") vs=Some(function_body guestFn_state_init,(FEMPTY |++ ZIP(List.map fst args,vs),One))).
{ unfold lookup_code;rewrite D;change [(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)] with args.
assert(Dist:ALL_DISTINCT(List.map fst args)=true) by reflexivity;rewrite Dist.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
pose proof (@ordered_state_init_price F vs _ _ One L s r t M (fun _=>Layout s R M) E Nt) as T.
pose proof (source_segment_bound _ s k (proj1(guest_segment_lookup _ _ _ _ D)) (proj1 M) W) as B.
rewrite E in B;cbn [snd] in B;unfold init_segment_work,segment_price;lia.
Qed.
End Qz281.

Module Qz282.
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

Import Qz5e Qz7f Qzc.
Import Qz27c Qzb3 Qz1c.
Import string.
Import mlstring.
Import Ast.
Import Qz3 Qz5.
Definition trie_row_parts:=match function_body guestFn_build_mpt_indexed with
DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq (While g b) _)))=>(g,b)
| _=>(Const(n2w 0),panLang.Skip) end.
Definition trie_row:=snd trie_row_parts.
Definition trie_index:=indexed_address (strlit "slice_arr") (strlit "i") 16.
Lemma trie_row_reads {F} (s t:state 64 F):mapped s ->evaluate(trie_row,s)=(None,t) ->
exists w,eval s trie_index=Some(ValWord w) /\ sourceBase<=w2n w<heapEnd.
Proof.
intros M E;destruct(normal_bind _ _ _ _ _ s t E) as (vs & p & ls & sh & val & z & u & Args & Look & Run & Tail & _).
destruct(seq_done _ _ _ _ Tail) as (v & Call & _).
set(mid:=set_var (strlit "klen") val (set_locals (locals s) z)) in *.
rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
match type of Call with context[extra.OPT_MMAP _ ?es]=>destruct (extra.OPT_MMAP (eval mid) es) eqn:All;[|discriminate Call] end.
change (extra.OPT_MMAP (eval mid)
[Var Local(strlit "m");Var Global(strlit "mpt_key_scratch");Var Local(strlit "klen");
panLang.Load One trie_index;panLang.Load One (Op Add [Var Local(strlit "slice_arr");Panop Mul [Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])]=Some l) in All.
destruct(eval mid (panLang.Load One trie_index)) as [loaded|] eqn:Read.
2:{ cbn [extra.OPT_MMAP] in All;rewrite Read in All;
destruct(eval mid (Var Local(strlit "m"))), (eval mid (Var Global(strlit "mpt_key_scratch"))),
(eval mid (Var Local(strlit "klen")));discriminate All. }
assert(Map:mapped mid) by (exact(mapped_preserved _ _ _ _ Run M)).
destruct(loaded_inside false trie_index mid loaded (proj2 Map) Read) as (w & A & Inside).
destruct(indexed_inputs mid (strlit "slice_arr") (strlit "i") 16 _ A) as (base & idx & B & I & Eq);injection Eq as ->.
exists(indexed_word base idx 16);split;[|exact Inside].
unfold trie_index;apply indexed_eval;unfold has_word,mid in *;cbn [set_var set_locals locals] in B,I;
rewrite FLOOKUP_UPDATE in B,I;exact B || exact I.
Qed.

Definition trie_trip_limit:=window_budget 16.
Import Qz81.
Theorem trie_rows_budget {F} root (start:state 64 F) b:reached_budget root start trie_row b ->
let g:=fst trie_row_parts in let c:=statement_steps (While g trie_row) in
reached_budget root start (While g trie_row) (c+(c+b)*trie_trip_limit).
Proof.
intros Price g c s r t h Reached M E good W.
set(rank:=fun st:state 64 F=>1+index_rank (strlit "slice_arr") (strlit "i") 16 1 st).
assert (Bound:h<=c+(c+b)*rank s).
{ eapply (ranked_fine_work statement_steps g trie_row (fun st k=>mapped st /\ reached root start (While g trie_row) st /\ k=rank st) b);
[|exact(conj M (conj Reached eq_refl))|exact E|exact good|exact W].
intros st k v res u [Map [At ->]] G nz clk B nt.
assert(Row:reached root start trie_row (dec_clock st)) by
(eapply reached_child;[exact At|eapply while_body_run;eassumption || lia]).
split;[intros j;exact(Price (dec_clock st) res u j Row Map B nt)|].
destruct res as [exit|];[destruct exit|];try solve [unfold rank;lia].
- exfalso;exact(no_continue_checked trie_row eq_refl _ _ B).
- destruct(trie_row_reads (dec_clock st) u Map B) as (w & A & Inside).
destruct(indexed_inputs (dec_clock st) (strlit "slice_arr") (strlit "i") 16 _ A) as (p & i & P & I & Eq);injection Eq as ->.
pose proof(nested_stride_sound (strlit "slice_arr") trie_row 0 eq_refl (dec_clock st) p P) as Fixed.
pose proof(nested_stride_sound (strlit "i") trie_row 1 eq_refl (dec_clock st) i I) as Step.
rewrite B,(proj1 WORD_ADD_0) in Fixed;rewrite B in Step.
exists(rank u);split;[|split;[exact(mapped_preserved _ _ _ _ B Map)|split;[|reflexivity]]].
2:{ eapply reached_child;[exact At|eapply while_next_run with (w:=v) (r:=None);[exact G|exact nz|lia|exact B|left;reflexivity]]. }
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ 16 Fixed Step),indexed_addr_advance.
unfold trie_index,dec_clock in A;rewrite eval_set_clock in A;rewrite A;cbn [ValWord].
apply N.add_lt_mono_l,arena_rank_decreases;[split;reflexivity || discriminate|exact Inside]. }
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,index_rank,trie_trip_limit,window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Example trie_window_checked:trie_trip_limit=1944059872.
Proof. vm_compute;reflexivity. Qed.
End Qz282.

Module Qz283.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Definition trie_helpers:=add_with_ticks validation_prices (strlit "mpt_new").
Definition trie_fixed f:=normal_lookup trie_helpers f.
Definition trie_prices_at (update digest:N) f:=
if bool_decide(f=strlit "mpt_set") then Some update else
if bool_decide(f=strlit "mpt_root") then Some digest else trie_fixed f.
Definition trie_extra row (g:exp 64)(body:prog 64):=Some((statement_steps(While g body)+row)*trie_trip_limit).


Definition trie_fine_work update digest:=7776239615+1944059872*(350488137400481480873+update)+digest.
Ltac reduce_trie_calls update digest:=
change (trie_prices_at update digest (strlit "heap_mark")) with (Some 2);
change (trie_prices_at update digest (strlit "heap_release")) with (Some 5);
change (trie_prices_at update digest (strlit "rlp_encode_word")) with (Some 350488137400481480848);
change (trie_prices_at update digest (strlit "mpt_new")) with (Some 100);
change (trie_prices_at update digest (strlit "mpt_set")) with (Some update);
change (trie_prices_at update digest (strlit "mpt_root")) with (Some digest).




Lemma trie_fixed_sound {F}:@normal_env F trie_fixed.
Proof. exact(add_with_ticks_sound validation_prices (strlit "mpt_new") (@validation_prices_sound F)). Qed.
Local Opaque trie_fixed.
Lemma trie_reached_prices {F} root (start:state 64 F) update digest:
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_env root start (trie_prices_at update digest).
Proof.
intros U R f ps p sh n D;unfold trie_prices_at.
destruct(bool_decide(f=strlit "mpt_set")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_mpt_set,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact U. }
destruct(bool_decide(f=strlit "mpt_root")) eqn:C2.
{ apply bool_decide_spec in C2;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One))) by (vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact R. }
intros Q;apply everywhere_reached;exact(@trie_fixed_sound F f ps p sh n D Q).
Qed.
End Qz283.

Module Qz284.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz27d.
Section OpenLoops.
Variable symbolic:exp 64->prog 64->option open_cost.
Fixpoint symbolic_loop_quote (env:mlstring->option open_cost) (p:prog 64):option open_cost:=
prefix_open (statement_steps p) (match p with
|Dec _ _ _ q=>symbolic_loop_quote env q
|Seq a b=>sum_open (symbolic_loop_quote env a)(symbolic_loop_quote env b)
|If _ a b=>join_open max_static (symbolic_loop_quote env a)(symbolic_loop_quote env b)
|DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q)))) f _=>sum_open (env f)(symbolic_loop_quote env q)
|panLang.Call _ f _=>env f
|While g b=>symbolic g b
|_=>Some(static_cost 0) end).
Theorem symbolic_loop_correct loops prices env callee:(forall g b,quoted_by prices (symbolic g b)(loops g b)) ->(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (symbolic_loop_quote env p)(normal_quote_using loops callee p).
Proof.
intros Loops Calls;fix IH 1;intro p;destruct p;apply prefix_quoted;try solve[exact(static_quoted prices (Some 0))|apply Loops|apply IH|apply sum_quoted;apply IH|apply max_quoted;apply IH|apply sum_quoted;[apply Calls|apply IH]].
destruct o as [[dst [[tag [key h]]|]]|];try apply Calls;apply sum_quoted;[apply Calls|apply IH].
Qed.

End OpenLoops.
Definition open_loop_quote (loops:exp 64->prog 64->option N):=
symbolic_loop_quote (fun g b=>option_map static_cost (loops g b)).
Lemma open_loop_correct loops prices env callee:(forall f,quoted_by prices (env f)(callee f)) ->
forall p,quoted_by prices (open_loop_quote loops env p)(normal_quote_using loops callee p).
Proof. apply symbolic_loop_correct;intros;apply static_quoted. Qed.
End Qz284.

Module Qz285.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Definition payload_deps:=List.map strlit ["rlp_bytes_encoded_len";"rlp_word_encoded_len";"withdrawal_rlp_len";"block_rlp_length";"rlp_finish_list";"encode_withdrawal_rlp";"encode_execution_requests";"sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish";"sha256";"compute_requests_hash"].
Definition payload_tick_table:=fold_left add_nested payload_deps (header_costs |+ (strlit "sha256",sha_ticks)).
Definition payload_fixed:=routine_price payload_tick_table.
Definition header_env (trie:N) f:=if bool_decide(f=strlit "build_mpt_indexed") then Some trie else payload_fixed f.
Import Qz284 Qz27d.
Definition withdrawal_loop:=counted_loop_extra payload_fixed 1.
Definition header_fine_calc trie:=normal_quote_using withdrawal_loop (header_env trie) (function_body guestFn_payload_header).
Definition symbolic_header_price f:=if bool_decide(f=strlit "build_mpt_indexed") then Some(0,[f])
else option_map static_cost (payload_fixed f).
Definition header_fixed_work:=27726207308597639136739510229484723174299859.
Example header_structure:open_loop_quote withdrawal_loop symbolic_header_price (function_body guestFn_payload_header)=Some(header_fixed_work,[strlit "build_mpt_indexed";strlit "build_mpt_indexed"]).
Proof. vm_compute;reflexivity. Qed.
Lemma header_reflects trie:header_fine_calc trie=Some(header_fixed_work+2*trie).
Proof.
assert(C:forall f,quoted_by (fun _=>trie) (symbolic_header_price f) (header_env trie f)).
{ intros f;unfold symbolic_header_price,header_env;destruct(bool_decide _);[|apply static_quoted].
intros t [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
pose proof(open_loop_correct _ _ _ _ C _ _ header_structure) as H;unfold header_fine_calc;rewrite H;f_equal;
change (header_fixed_work+(trie+(trie+0))=header_fixed_work+2*trie);lia.
Qed.
Lemma payload_fixed_sound {F}:@normal_env F payload_fixed.
Proof.
apply routine_price_sound;apply(fold_property add_nested (@term_sound F) (@add_nested_sound F)).
apply put_term;[apply header_costs_sound|exact sha_budget].
Qed.
Lemma withdrawal_checks {F} p:@loop_obligations withdrawal_loop F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [loop_obligations];try exact I;try solve [split;apply IH|apply IH].
- intros extra Q;unfold withdrawal_loop in Q;cbn [counted_loop_extra] in Q.
destruct(normal_quote_using _ payload_fixed p) as [n|] eqn:B;[|discriminate].
exact(terminating_iteration_price _ _ _ _ Q (normal_quote_using_sound _ _ (@payload_fixed_sound F) _ _ (default_loops p) B)).
- destruct o as [[dst [[tag [v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque payload_fixed.
End Qz285.

Module Qz286.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c2 Qz1c7 Qz27b Qz81 Qz7f Qz80 Qzc Qz10 Qz11 Qz5 Qz3 Qz18 Qzf Qz173 Qze7.
Open Scope N_scope.
Definition row_fees (processing:N) f:=if bool_decide(f=strlit "process_transaction") then Some processing
else if bool_decide(f=strlit "decode_transaction") then Some mapped_decoder_price else None.
Lemma row_quote processing:normal_quote (row_fees processing) tx_iteration=Some(26+mapped_decoder_price+processing).
Proof.
change (Some (14+(mapped_decoder_price+(1+(1+(1+((3+processing)+(1+(1+4))))))))=Some(26+mapped_decoder_price+processing));f_equal;lia.
Qed.
Lemma priced_row {F} root (start:state 64 F) processing:
reached_budget root start tx_body processing -> reached_budget root start tx_iteration (26+mapped_decoder_price+processing).
Proof.
intro P;refine(reached_quote_sound root start _ _ _ _ _ (default_loops _) (row_quote processing)).
intros f ps p sh n D;unfold row_fees;destruct(bool_decide(f=strlit "process_transaction")) eqn:C.
{ apply bool_decide_spec in C;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(tx_body,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact P. }
destruct(bool_decide(f=strlit "decode_transaction")) eqn:C2;[|discriminate].
apply bool_decide_spec in C2;subst;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_transaction,One))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply everywhere_reached,mapped_decoder_budget.
Qed.
Import Qzb3.
Section LoopCredit.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable credit:state 64 F->N.

(** A completed row leaves the remaining processing credit for the next row.
    Every other exit can consume the entire balance. *)


Definition row_fixed:=30+mapped_decoder_price.





End LoopCredit.
Import GasLimit.
Section FundedLoop.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variables (available credit:state 64 F->N).






End FundedLoop.
End Qz286.

Module Qz287.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Definition block_deps:=List.map strlit ["lst_new";"htab_new";"bal_init";"state_fresh_tx";"track_ancestor_access";"add_to_bloom";"logs_bloom";"validate_block_access_list_gas_limit";"max"].
Definition block_prices:=fold_left add_with_ticks block_deps validation_prices.
Definition outside_price f:=match normal_lookup block_prices f with Some n=>Some n|None=>payload_fixed f end.
Import Qz1c2.
Definition block_calls:=List.map strlit ["process_unchecked_system_transaction";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition loop_name:=strlit "$transaction_loop".
Definition block_sites:=List.map strlit ["process_unchecked_system_transaction";"process_unchecked_system_transaction";"$transaction_loop";"process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed";"build_mpt_indexed";"build_mpt_indexed"].
Definition block_fixed:=370039900350725829049161433898367866962774903232904086765344000339461.
Definition outside_symbol f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(0,[f]) else option_map static_cost(outside_price f).
Definition outside_env (cost:mlstring->N) f:=if existsb (fun k=>bool_decide(f=k)) block_calls then Some(cost f) else outside_price f.
Definition block_work_quote cost:=normal_quote_using (fun _ _=>Some(cost loop_name)) (outside_env cost) block_body.
Definition block_work_total cost:=open_value cost (block_fixed,block_sites).
Lemma block_structure:symbolic_loop_quote (fun _ _=>Some(0,[loop_name])) outside_symbol block_body=Some(block_fixed,block_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma named_quote cost f:quoted_by cost (Some(0,[f])) (Some(cost f)).
Proof. intros t [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. Qed.
Theorem block_calculation cost:block_work_quote cost=Some(block_work_total cost).
Proof.
refine(symbolic_loop_correct _ _ _ _ _ _ _ _ _ block_structure).
- intros;apply named_quote.
- intro f;unfold outside_symbol,outside_env;destruct(existsb _ _);[apply named_quote|apply static_quoted].
Qed.
Lemma outside_price_sound {F}:@normal_env F outside_price.
Proof.
assert(Env:@normal_env F (normal_lookup block_prices)).
{ exact(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) block_deps
(fun a b H _=>add_with_ticks_sound a b H) block_deps validation_prices (fun b H=>H) validation_prices_sound). }
intros f args p sh n D;unfold outside_price;destruct(normal_lookup block_prices f) eqn:P;[intros [= <-];exact(Env _ _ _ _ _ D P)|exact(payload_fixed_sound _ _ _ _ _ D)].
Qed.
Local Opaque outside_price.
Definition block_callees {F} root (start:state 64 F) cost:=forall f args p sh,List.In f block_calls ->
FLOOKUP guest_table f=Some(args,(p,sh)) ->reached_budget root start p (cost f).
Theorem reached_block_work {F} root (start:state 64 F) cost:
block_callees root start cost -> reached_budget root start tx_loop (4+cost loop_name) ->
reached_budget root start block_body (block_work_total cost).
Proof.
intros Calls Loop;refine(reached_quote_with_loops root start (fun _ _=>Some(cost loop_name)) (outside_env cost) _ block_body _ _ (block_calculation cost)).
- intros f ps p sh n D;unfold outside_env;destruct(existsb (fun k=>bool_decide(f=k)) block_calls) eqn:H.
+ intros [= <-];apply existsb_exists in H as (k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro Q;apply everywhere_reached;exact(outside_price_sound _ _ _ _ _ D Q).
- unfold block_body,function_body;cbn [guestFn_execute_block body reached_loops].
repeat apply conj;try exact I;intros extra H;apply (f_equal (fun o:option N=>match o with Some n=>n|None=>0 end)) in H;cbn beta iota in H;subst extra;exact Loop.
Qed.
End Qz287.

Module Qz288.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz173 Qze7 Qze0 Qz4d Qzdf Qz1 Qz81 Qz3 Qz4c Qz5c Qzd0.
Open Scope N_scope.
Definition intrinsic_body:=function_body guestFn_calculate_intrinsic_cost.











(** The block meter only consumes the floor of a successful calculation. *)
End Qz288.

Module Qz289.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz288 Qzdf Qz173 Qze7 Qze0 Qzf7 Qz81 Qze3 Qz3 Qz5 Qzd0 Qze6.
Open Scope N_scope.
Definition validate_body:=function_body guestFn_validate_transaction.
Definition validate_tail:=match validate_body with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition return_mark (p:prog 64):=match p with panLang.Return _=>true|_=>false end.








Import Qz174 Qze5 Qze4 Qz4d Qz67 Qz1 Qz9e.
Import extra.
Import Qzd4.
End Qz289.

Module Qz28a.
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










Definition outside_obligations {F} root (start:state 64 F) other:=forall f args p sh,
List.In f block_calls ->f<>strlit "build_mpt_indexed" -> FLOOKUP guest_table f=Some(args,(p,sh)) ->
reached_budget root start p (other f).


Lemma block_loop_label:~List.In loop_name block_calls.
Proof. unfold block_calls,loop_name;cbn [List.map List.In];intuition discriminate. Qed.
End Qz28a.

Module Qz28b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Import Qz1a6.
Definition system_helpers:=List.map strlit ["htab_new";"state_fresh_tx";"te_new";"msg_new";"is_zero_bytes";"ld_be64";"extract_deposit_data";"requests_append";"scratch_release";"frame_mem_release"].
Definition system_table:=fold_left add_with_ticks system_helpers Qz1a6.access_leaf_table.
Definition system_lookup:=normal_lookup system_table.
Definition request_extra:=counted_loop_extra system_lookup 2.
Definition named_system (allowed:list mlstring) f:=if existsb(fun k=>bool_decide(f=k)) allowed then Some(0,[f])
else option_map static_cost(system_lookup f).
Definition priced_system (allowed:list mlstring) cost f:=if existsb(fun k=>bool_decide(f=k)) allowed then Some(cost f) else system_lookup f.
Definition request_shape allowed fn:=open_loop_quote request_extra (named_system allowed) (function_body fn).
Definition raw_sites:=List.map strlit ["process_message_call";"incorporate_tx_into_block"].
Definition check_sites:=[strlit "process_unchecked_system_transaction"].
Definition general_sites:=[strlit "process_checked_system_transaction"].
Definition raw_fixed:=4971464577897956904325267353802505861108327783672033485668820.
Definition check_fixed:=4971464577897956904325267353802505861108327783663026656286374.
Definition general_fixed:=1242866154889606434550655056883688600822341367964948145268068.
Lemma raw_quote:request_shape raw_sites guestFn_process_unchecked_system_transaction=Some(raw_fixed,raw_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma checked_quote:request_shape check_sites guestFn_process_checked_system_transaction=Some(check_fixed,check_sites).
Proof. vm_compute;reflexivity. Qed.
Lemma general_quote:request_shape general_sites guestFn_process_general_purpose_requests=
Some(general_fixed,List.repeat (strlit "process_checked_system_transaction") 4).
Proof. vm_compute;reflexivity. Qed.
Lemma system_lookup_sound {F}:@normal_env F system_lookup.
Proof.
exact(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) system_helpers
(fun a b H _=>add_with_ticks_sound a b H) system_helpers Qz1a6.access_leaf_table (fun b H=>H) Qz1a6.access_leaf_table_sound).
Qed.
Lemma request_checks {F} p:@loop_obligations request_extra F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- intros extra Q;unfold request_extra in Q;cbn [counted_loop_extra] in Q.
destruct(normal_quote_using _ system_lookup p) as [n|] eqn:B;[|discriminate].
exact(terminating_iteration_price _ _ _ _ Q (counted_quote_sound _ 1 system_lookup_sound _ _ B)).
- destruct o as [[dst [[tag [v handler]]|]]|];try exact I;apply IH.
Qed.
Local Opaque system_lookup.
Definition system_callees {F} root (start:state 64 F) allowed cost:=forall f args p sh,
List.In f allowed ->FLOOKUP guest_table f=Some(args,(p,sh)) ->reached_budget root start p (cost f).
Theorem priced_system_work {F} root (start:state 64 F) allowed cost fn profile:
system_callees root start allowed cost -> request_shape allowed fn=Some profile ->
reached_budget root start (function_body fn) (open_value cost profile).
Proof.
intros Calls Q;refine(reached_quote_sound root start request_extra (priced_system allowed cost) _ _ _ (request_checks _) _).
- intros f args p sh n D;unfold priced_system;destruct(existsb _ allowed) eqn:E.
+ intros [= <-];apply existsb_exists in E as (k & Mem & Eq);apply bool_decide_spec in Eq;subst;exact(Calls _ _ _ _ Mem D).
+ intro V;apply everywhere_reached;exact(system_lookup_sound _ _ _ _ _ D V).
- refine(open_loop_correct _ _ _ _ _ _ _ Q);intro f;unfold named_system,priced_system.
destruct(existsb _ allowed);[|apply static_quoted].
intros x [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity.
Qed.
Definition raw_work message merge:=raw_fixed+message+merge.
Definition checked_work message merge:=check_fixed+raw_work message merge.
Definition general_work message merge:=general_fixed+4*checked_work message merge.
Ltac use_decl D fn body args result H:=
let L:=fresh in assert(L:FLOOKUP guest_table (strlit fn)=Some(args,(function_body body,result))) by(vm_compute;reflexivity);
rewrite L in D;injection D as _ <- _;exact H.
Lemma raw_system_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_message_call) message ->
reached_budget root start (function_body guestFn_incorporate_tx_into_block) merge ->
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_work message merge).
Proof.
intros M B;set(cost:=fun f=>if bool_decide(f=strlit "process_message_call") then message else merge).
assert(Env:system_callees root start raw_sites cost).
{ intros f ps p sh Mem D;change (strlit "process_message_call"=f \/strlit "incorporate_tx_into_block"=f \/ False) in Mem.
destruct Mem as [<-|[<-|[]]].
- change (reached_budget root start p message);use_decl D "process_message_call" guestFn_process_message_call [(strlit "msg",One)] One M.
- change (reached_budget root start p merge);use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block (@nil (mlstring*shape)) One B. }
pose proof(priced_system_work _ _ _ _ _ _ Env raw_quote) as W.
change (reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_fixed+(message+(merge+0)))) in W.
unfold raw_work;replace(raw_fixed+message+merge) with (raw_fixed+(message+(merge+0))) by lia;exact W.
Qed.
Lemma checked_system_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_unchecked_system_transaction) (raw_work message merge) ->
reached_budget root start (function_body guestFn_process_checked_system_transaction) (checked_work message merge).
Proof.
intro U;set(cost:=fun _:mlstring=>raw_work message merge).
assert(Env:system_callees root start check_sites cost).
{ intros f ps p sh [<-|[]] D;use_decl D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction
[(strlit "target",One);(strlit "data",One);(strlit "data_n",One)] One U. }
pose proof(priced_system_work _ _ _ _ _ _ Env checked_quote) as W.
change (reached_budget root start (function_body guestFn_process_checked_system_transaction) (check_fixed+(raw_work message merge+0))) in W.
rewrite N.add_0_r in W;exact W.
Qed.
Theorem general_request_work {F} root (start:state 64 F) message merge:
reached_budget root start (function_body guestFn_process_message_call) message ->
reached_budget root start (function_body guestFn_incorporate_tx_into_block) merge ->
reached_budget root start (function_body guestFn_process_general_purpose_requests) (general_work message merge).
Proof.
intros M B;pose proof(checked_system_work _ _ _ _ (raw_system_work _ _ _ _ M B)) as C.
set(cost:=fun _:mlstring=>checked_work message merge).
assert(Env:system_callees root start general_sites cost).
{ intros f ps p sh [<-|[]] D;use_decl D "process_checked_system_transaction" guestFn_process_checked_system_transaction [(strlit "target",One)] One C. }
pose proof(priced_system_work _ _ _ _ _ _ Env general_quote) as W.
set(v:=checked_work message merge) in *.
change (reached_budget root start (function_body guestFn_process_general_purpose_requests) (general_fixed+(v+(v+(v+(v+0)))))) in W.
unfold general_work;fold v;replace(general_fixed+4*v) with (general_fixed+(v+(v+(v+(v+0))))) by lia;exact W.
Qed.
End Qz28b.

Module Qz28c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Import Qz1a6.
Import Qz28b Qz1ee.
Definition ether_deps:=List.map strlit ["htab_item";"htab_del";"jdel";"jset";"set_account";"destroy_storage";"destroy_account";"u256_is_zero";"u256_add";"acct_is_empty";"modify_state_commit";"acct_copy";"create_ether";"mul64x64";"u256_mul"].
Definition ether_table:=fold_left add_counted_call ether_deps system_table.
Definition ether_lookup:=normal_lookup ether_table.
Definition ether_loops:=counted_loop_extra ether_lookup 1.
Definition withdraw_calls:=[strlit "incorporate_tx_into_block"].
Definition withdraw_symbol f:=if bool_decide(f=strlit "incorporate_tx_into_block") then Some(0,[f])
else option_map static_cost(ether_lookup f).
Definition withdrawals_shape:=open_loop_quote ether_loops withdraw_symbol (function_body guestFn_process_withdrawals).
Definition withdrawals_fixed:=91707334739996094044070975941090572139322628231525354636366121820823336204167638.
Example withdrawals_reflect:withdrawals_shape=Some(withdrawals_fixed,withdraw_calls).
Proof. vm_compute;reflexivity. Qed.
Import Qzcf.
Local Opaque system_table.
Lemma ether_lookup_sound {F}:@normal_env F ether_lookup.
Proof.
unfold ether_lookup,ether_table;refine(fold_selected add_counted_call (fun m=>@normal_env F (normal_lookup m)) ether_deps _ ether_deps system_table (fun b H=>H) system_lookup_sound).
intros m f Env _;unfold add_counted_call;destruct(FLOOKUP guest_table f) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps b sh j Env D (counted_quote_sound _ 2 Env b j Q)).
Qed.
Local Opaque ether_lookup.
Definition withdrawals_env (inc:N) f:=if bool_decide(f=strlit "incorporate_tx_into_block") then Some inc else ether_lookup f.
Theorem withdrawal_work {F} root (start:state 64 F) inc:
reached_budget root start (function_body guestFn_incorporate_tx_into_block) inc ->
reached_budget root start (function_body guestFn_process_withdrawals) (withdrawals_fixed+inc).
Proof.
intro Merge.
assert(Env:reached_env root start (withdrawals_env inc)).
{ intros f ps p sh n D;unfold withdrawals_env;destruct(bool_decide _) eqn:F0.
- apply bool_decide_spec in F0;subst;intros [= <-];use_decl D "incorporate_tx_into_block" guestFn_incorporate_tx_into_block (@nil (mlstring*shape)) One Merge.
- intros Q;apply everywhere_reached;exact(ether_lookup_sound _ _ _ _ _ D Q). }
assert(Q:quoted_by (fun _:mlstring=>inc) withdrawals_shape (normal_quote_using ether_loops (withdrawals_env inc) (function_body guestFn_process_withdrawals))).
{ apply open_loop_correct;intro f;unfold withdraw_symbol,withdrawals_env;destruct(bool_decide _);[|apply static_quoted].
intros c [= <-];unfold open_value;cbn [fst snd map fold_right];rewrite N.add_0_r;reflexivity. }
specialize(Q _ withdrawals_reflect);change (normal_quote_using ether_loops (withdrawals_env inc) (function_body guestFn_process_withdrawals)=Some(withdrawals_fixed+(inc+0))) in Q;rewrite N.add_0_r in Q.
refine(reached_quote_sound root start ether_loops (withdrawals_env inc) Env _ _ _ Q).
unfold function_body;cbn [guestFn_process_withdrawals body loop_obligations];repeat apply conj;try exact I.
intros v P;unfold ether_loops in P;cbn [counted_loop_extra] in P.
match type of P with context[normal_quote_using ?e ?env ?p]=>destruct(normal_quote_using e env p) eqn:Row;[|discriminate] end.
exact(terminating_iteration_price _ _ _ _ P (counted_quote_sound _ 0 ether_lookup_sound _ _ Row)).
Qed.
End Qz28c.

Module Qz28d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Import Qz14f Qzcf.
Definition access_leaf_table:=validation_prices |+ (strlit "htab_find_leaf",167189148973).
Definition access_helpers:=List.map strlit ["htab_item";"htab_has"].
Definition access_calls:=fold_left add_with_ticks access_helpers access_leaf_table.
Definition access_check:=function_body guestFn_validate_block_access_list_gas_limit.
Definition access_check_quote:=counted_quote (normal_lookup access_calls) 2 access_check.
Definition access_check_price:=1792744387588633399111040715717100026696692364388999.
Lemma access_check_reflects:access_check_quote=Some access_check_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque validation_prices.
Lemma access_calls_sound {F}:@normal_env F (normal_lookup access_calls).
Proof.
apply(fold_selected add_with_ticks (fun m=>@normal_env F (normal_lookup m)) access_helpers
(fun a b H _=>add_with_ticks_sound a b H) access_helpers access_leaf_table (fun b H=>H)).
apply(put_body_bound validation_prices (strlit "htab_find_leaf") [(strlit "t",One);(strlit "key",One)]
(function_body guestFn_htab_find_leaf) One 167189148973);[apply validation_prices_sound|vm_compute;reflexivity|].
apply (@from_ticks_sound F _ (2+mapped_cells));[vm_compute;reflexivity|exact mapped_leaf_budget].
Qed.
Theorem block_access_gas_work {F}:@fine_budget F statement_steps access_check access_check_price.
Proof. exact(counted_quote_sound _ 2 access_calls_sound _ _ access_check_reflects). Qed.
End Qz28d.

Module Qz28e.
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
Definition remaining_prices message merge access_list state_root (f:mlstring):=
if bool_decide(f=strlit "process_unchecked_system_transaction") then raw_work message merge
else if bool_decide(f=strlit "process_withdrawals") then withdrawals_fixed+merge
else if bool_decide(f=strlit "process_general_purpose_requests") then general_work message merge
else if bool_decide(f=strlit "build_block_access_list_rlp") then access_list
else if bool_decide(f=strlit "validate_block_access_list_gas_limit") then access_check_price
else state_root.




Definition remaining_work {F} root (start:state 64 F) m i a s:=
reached_budget root start (function_body guestFn_process_message_call) m /\
reached_budget root start (function_body guestFn_incorporate_tx_into_block) i /\
reached_budget root start (function_body guestFn_build_block_access_list_rlp) a /\
reached_budget root start (function_body guestFn_compute_state_root) s.
Lemma priced_outside {F} root (start:state 64 F) m i a s:
remaining_work root start m i a s ->outside_obligations root start (remaining_prices m i a s).
Proof.
intros (M & I0 & A & S) f ps p sh Member No D.
unfold block_calls in Member;cbn [map List.In] in Member;destruct Member as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
- use_decl D "process_unchecked_system_transaction" guestFn_process_unchecked_system_transaction [(strlit "target",One);(strlit "data",One);(strlit "data_n",One)] One (raw_system_work root start m i M I0).
- use_decl D "process_withdrawals" guestFn_process_withdrawals [(strlit "pl",One)] One (withdrawal_work root start i I0).
- use_decl D "process_general_purpose_requests" guestFn_process_general_purpose_requests (@nil (mlstring*shape)) One (general_request_work root start m i M I0).
- use_decl D "build_block_access_list_rlp" guestFn_build_block_access_list_rlp (@nil (mlstring*shape)) (Comb [One;One]) A.
- use_decl D "validate_block_access_list_gas_limit" guestFn_validate_block_access_list_gas_limit [(strlit "block_gas_limit",One)] One (everywhere_reached root start _ _ (@block_access_gas_work F)).
- use_decl D "compute_state_root" guestFn_compute_state_root [(strlit "out",One)] One S.
- contradiction No;reflexivity.
Qed.
End Qz28e.

Module Qz28f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1 Qz25 Qz19.
Open Scope N_scope.

Import Qz26 Qz42.
Lemma while_no_continue {F} g p (s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Continue,t).
Proof.
remember(clock s) as n eqn:C;revert s C;induction n as [n IH] using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as [[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(clock s=?0) eqn:Zero;[discriminate E|].
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E.
all:pose proof(evaluate_clock _ _ _ _ B) as Bound;cbn [clock dec_clock set_clock] in Bound;
apply N.eqb_neq in Zero;exact(IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Fixpoint framed_stride key (p:prog 64) : option N :=
match p with
| Seq a b=>match framed_stride key a,framed_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end
| If _ a b=>match framed_stride key a,framed_stride key b with
| Some x,Some y=>if x=?y then Some x else None | _,_=>None end
| Dec name _ _ q | DecCall name _ _ _ q=>if decide (key=name) then None else framed_stride key q
| Call (Some(Some(Local,name),None)) _ _=>if decide (key=name) then None else Some 0
| Call (Some(None,None)) _ _=>Some 0
| Call _ _ _=>None
| While _ b=>if Qz42.framed key b then Some 0 else None
| _=>counter_effect key p end.
Lemma framed_stride_sound {F} key p d : framed_stride key p=Some d ->
@acts F key p (fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve [apply acts_checked;exact C].
- cbn [framed_stride] in C;destruct (decide (key=m));[discriminate C|];apply acts_decl;auto.
- cbn [framed_stride] in C;destruct (framed_stride key p1) as [n|] eqn:A,
(framed_stride key p2) as [k|] eqn:B;try discriminate C;injection C as <-.
set (f:=fun w:word 64=>(w+n2w n)%w);set (g:=fun w:word 64=>(w+n2w k)%w).
replace (fun w:word 64=>(w+n2w(n+k))%w) with (fun w=>g(f w)) by
(apply functional_extensionality;intro w;unfold f,g;rewrite <- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply acts_seq;[apply IHp1|apply IHp2];reflexivity.
- cbn [framed_stride] in C;destruct (framed_stride key p1) as [n|],(framed_stride key p2) as [k|];try discriminate C.
destruct (N.eqb_spec n k) as [<-|];[|discriminate C];injection C as <-;apply acts_if;[apply IHp1|apply IHp2];reflexivity.
- cbn [framed_stride] in C;destruct (Qz42.framed key p) eqn:B;[|discriminate];injection C as <-.
intros s w W;rewrite (proj1 WORD_ADD_0);destruct(evaluate(While e p,s)) as [[r|] t] eqn:E;[destruct r|];try exact I.
+ exact(while_no_continue _ _ s t E).
+ change (has_word t key w);unfold has_word;rewrite (while_keeps_slot _ e _ (framed_sound key p B) s t None E I);exact W.
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+ cbn [framed_stride] in C;destruct (decide (key=name));[discriminate C|].
injection C as <-. intros st w W;rewrite (proj1 WORD_ADD_0);exact (assigned_call_keeps _ _ _ _ n st w W).
+ apply acts_checked;exact C.
- cbn [framed_stride] in C;destruct (decide (key=m));[discriminate C|];apply bound_call_acts;auto.
Qed.
End Qz28f.

Module Qz290.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.

Import Qz81 Qzb7.
Import Qz28f.
Definition framed_iteration (g:exp 64) body b:=
let price key limit:=if limit <? dimword 64 then match framed_stride key body with
| Some 1=>Some ((statement_steps (While g body)+b)*limit) | _=>None end else None in
match g with Cmp Lower (Var Local key) rhs=>price key (literal_limit rhs)
| Cmp Less (Var Local key) rhs=>price key (signed_limit rhs) | _=>None end.
Fixpoint framed_extra callee depth g b:option N:=match depth with O=>loop_extra_price statement_steps g b
| S d=>match normal_quote_using (framed_extra callee d) callee b with
| Some n=>framed_iteration g b n|None=>None end end.
Definition framed_quote callee depth:=normal_quote_using (framed_extra callee depth) callee.
Lemma framed_unit_work {F} (valid:prog 64 -> state 64 F -> Prop) project key guard body limit price
(step:forall s q u,mapped s -> valid (While guard body) s -> child_run (While guard body) s q u -> valid q u)
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,mapped s -> valid (While guard body) s -> eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:framed_stride key body=Some 1)
(cost:contextual_budget valid body price) :
let p:=While guard body in contextual_budget valid p (statement_steps p+(statement_steps p+price)*limit).
Proof.
intros p s r t k Reach M E good W.
set (rank:=fun st:state 64 F=>limit-ordered_index project st key).
eapply N.le_trans with (m:=statement_steps p+(statement_steps p+price)*rank s);[|unfold rank;nia].
eapply (ranked_fine_work statement_steps guard body (fun st j=>valid p st /\ mapped st /\ j=rank st) price);
[|exact (conj Reach (conj M eq_refl))|exact E|exact good|exact W].
intros st j v res u [Here [Map ->]] G nz fuel run ok;split.
- intros h H;exact (cost (dec_clock st) res u h (step _ _ _ Map Here (while_body_run _ _ _ _ G nz ltac:(lia))) Map run ok H).
- destruct (taken _ _ Map Here G nz) as (w & word & lt).
pose proof (framed_stride_sound _ _ _ stride (dec_clock st) w word) as delta;rewrite run in delta.
unfold rank;rewrite (ordered_index_word _ _ _ _ word).
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-project (w+n2w 1)%w);rewrite next by exact lt;split;[lia|].
split;[eapply step;[exact Map|exact Here|eapply while_next_run;[exact G|exact nz|lia|exact run|auto]]|].
split;[exact (mapped_preserved _ _ _ _ run Map)|rewrite (ordered_index_word _ _ _ _ delta),next by exact lt;reflexivity].
Qed.
Lemma framed_iteration_price {F} (valid:prog 64 -> state 64 F -> Prop) g body b extra
(step:forall s q u,mapped s -> valid (While g body) s -> child_run (While g body) s q u -> valid q u) :
framed_iteration g body b=Some extra -> contextual_budget valid body b ->
contextual_budget valid (While g body) (statement_steps (While g body)+extra).
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [framed_iteration] in Q;match type of Q with context [?l <? ?u]=>destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (framed_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (framed_unit_work valid w2n);[exact step| | |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v _ _ G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & word & U & L).
exists w;split;[exact word|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (framed_unit_work valid signed_index);[exact step| | |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros;eapply signed_guard_taken;eassumption.
Qed.

Lemma reached_framed_quote {F} root (start:state 64 F) callee d :
reached_env root start callee -> forall p n,framed_quote callee d p=Some n -> reached_budget root start p n.
Proof.
intros env;induction d as [|d IH].
- intros p n;apply reached_quote_sound;[exact env|apply default_loops].
- intros p n;apply reached_quote_with_loops;[exact env|].
revert p;fix rec 1;intro p;destruct p;cbn [reached_loops];try exact Logic.I;try solve [split;apply rec|apply rec].
+ intros extra E;cbn [framed_extra] in E.
destruct (normal_quote_using _ _ p) as [price|] eqn:P in E;[|discriminate].
eapply (framed_iteration_price (reached root start));[intros;eapply reached_child;eassumption|exact E|exact (IH p price P)].
+ destruct o as [[dst [[tag [key h]]|]]|];try exact Logic.I;apply rec.
Qed.
End Qz290.

Module Qz291.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.

Import Qz81 Qzb7.
Import Qz28f.
Import Qz290.
Import mlstring.
Definition limit_counter:=mlstring->exp 64->option N.
Definition capped_iteration (limits:limit_counter) (g:exp 64) (body:prog 64) b:=
match g with Cmp Less (Var Local key) upper=>
match limits key upper,framed_stride key body with
|Some cap,Some 1=>if cap <? dimword 64 then Some((statement_steps(While g body)+b)*cap) else None
|_,_=>None end|_=>None end.
Fixpoint capped_extra limits callee depth g b:option N:=match depth with O=>None
| S d=>match normal_quote_using (capped_extra limits callee d) callee b with
|Some n=>capped_iteration limits g b n|None=>None end end.


Definition counter_range {F} root (start:state 64 F) (limits:limit_counter) (g:exp 64) (body:prog 64):=
forall key upper cap,g=Cmp Less (Var Local key) upper ->limits key upper=Some cap ->
forall s v,mapped s ->reached root start (While g body) s ->eval s g=Some(ValWord v) ->v<>n2w 0 ->
exists w,has_word s key w /\ w2n w<cap.
Fixpoint counter_ranges {F} root (start:state 64 F) limits (p:prog 64):Prop:=match p with
| While g b=>counter_range root start limits g b /\counter_ranges root start limits b
| Seq a b|If _ a b=>counter_ranges root start limits a /\counter_ranges root start limits b
| Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b)))) _ _=>counter_ranges root start limits b
|_=>True end.
End Qz291.

Module Qz292.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285 Qz284 Qz27d Qz286.
Import Qz1a6.
Import Qz28b Qz1ee.
Import Qz28c Qz1dc.
Definition root_helpers:=List.map strlit ["htab_copy";"ws_storage_root_of";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"encode_account";"cache_get_root"].
Definition root_table:=fold_left add_counted_call root_helpers ether_table.
Definition root_basis f:=match normal_lookup root_table f with Some n=>Some n|None=>normal_lookup validation_prices f end.
Definition account_quote:=normal_quote root_basis (function_body guestFn_encode_account).
Definition root_lookup f:=if bool_decide(f=strlit "encode_account") then account_quote else root_basis f.
Definition state_calls (u d w:N) f:=
if bool_decide(f=strlit "mpt_set") then Some u else
if bool_decide(f=strlit "mpt_root") then Some d else
if bool_decide(f=strlit "mpt_from_witness") then Some w else root_lookup f.
Import Qz290.
Import Qz291.










Import Qzcf.
Local Opaque ether_table validation_prices.
Lemma root_table_sound {F}:@normal_env F (normal_lookup root_table).
Proof.
unfold root_table;refine(fold_selected add_counted_call (fun m=>@normal_env F (normal_lookup m)) root_helpers _ root_helpers ether_table (fun b H=>H) ether_lookup_sound).
intros m f Env _;unfold add_counted_call;destruct(FLOOKUP guest_table f) as [[ps [b sh]]|] eqn:D;[|exact Env].
destruct(counted_quote _ _ _) as [j|] eqn:Q;[|exact Env].
exact(put_body_bound m f ps b sh j Env D (counted_quote_sound _ 2 Env b j Q)).
Qed.
Lemma root_basis_sound {F}:@normal_env F root_basis.
Proof.
intros f ps p sh n D;unfold root_basis;destruct(normal_lookup root_table f) eqn:H;[intros [= <-];exact(root_table_sound _ _ _ _ _ D H)|exact(validation_prices_sound _ _ _ _ _ D)].
Qed.
Local Opaque root_basis.
Lemma root_lookup_sound {F}:@normal_env F root_lookup.
Proof.
intros f ps p sh n D;unfold root_lookup;destruct(bool_decide _) eqn:E;[|exact(root_basis_sound _ _ _ _ _ D)].
apply bool_decide_spec in E;subst;intro Q;assert(Work:@fine_budget F statement_steps (function_body guestFn_encode_account) n) by(exact(normal_quote_sound root_basis root_basis_sound _ n Q)).
use_decl D "encode_account" guestFn_encode_account [(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);(strlit "code_hash",One);(strlit "out",One)] One Work.
Qed.
Local Opaque root_lookup.
End Qz292.

Module Qz293.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qzc8 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz81 Qz219 Qz204 Qz221.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz207 Qz222 Qz223 Qz277 Qz227 Qz226 Qz1e Qz23 Qz218 Qz208.
Import Qz278 Qz27e.
Import Qz280 Qz63 Qz27f Qz206.
Import list.
Import Qz283 Qz292 Qz28b.
Lemma reached_arena_segment {F} root (start:state 64 F) name args body sh ticks:
FLOOKUP guest_table name=Some(args,(body,sh)) ->ALL_DISTINCT(List.map fst args)=true ->
@arena_callee F name ticks ->
(forall s,reached root start body s -> mapped s ->guest_arenas s) ->
reached_budget root start body (segment_price body ticks).
Proof.
intros D Dist Paid Layout s r t k Site M E Nt W.
set(vs:=List.map(fun arg:mlstring*shape=>shape_argument(snd arg))args).
assert(L:lookup_code guest_table name vs=Some(body,(FEMPTY |++ ZIP(List.map fst args,vs),sh))).
{ unfold lookup_code;rewrite D,Dist.
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true) by
(apply bool_decide_spec;unfold vs;clear;induction args;constructor;auto;symmetry;apply shape_argument_ok);rewrite B end;reflexivity. }
pose proof(Paid vs _ _ sh L s r t M (fun _=>Layout s Site M) E Nt) as T.
pose proof(source_segment_bound body s k (proj1(guest_segment_lookup _ _ _ _ D)) (proj1 M) W) as B.
rewrite E in B;cbn [snd] in B;unfold segment_price;lia.
Qed.
Definition witness_decode_work:=segment_price (function_body guestFn_decode_witness_to_mpt)
(ordered_function_ticks (strlit "decode_witness_to_mpt")).
Definition from_witness_calls f:=if bool_decide(f=strlit "decode_witness_to_mpt") then Some witness_decode_work else trie_fixed f.
Definition from_witness_quote:=normal_quote from_witness_calls (function_body guestFn_mpt_from_witness).
Definition from_witness_work:=29856989740528143166085383970818076481050440906619598180584523609119833.
Example from_witness_checked:from_witness_quote=Some from_witness_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque trie_fixed.
Theorem reached_witness_root {F} root (start:state 64 F):
(forall s,reached root start (function_body guestFn_decode_witness_to_mpt) s ->mapped s ->guest_arenas s) ->
reached_budget root start (function_body guestFn_mpt_from_witness) from_witness_work.
Proof.
intro Layout;refine(reached_quote_sound root start _ from_witness_calls _ _ _ (default_loops _) from_witness_checked).
intros f ps p sh n D;unfold from_witness_calls;destruct(bool_decide _) eqn:E.
- apply bool_decide_spec in E;subst f. intro P;apply (f_equal (fun x:option N=>match x with Some v=>v|None=>0 end)) in P;cbn beta iota in P;subst n.
assert(Decl:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
rewrite Decl in D;injection D as _ <- _.
exact(reached_arena_segment root start (strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)]
(function_body guestFn_decode_witness_to_mpt) One (ordered_function_ticks(strlit "decode_witness_to_mpt")) Decl eq_refl (@ordered_trie_price F) Layout).
- intros V;apply everywhere_reached;exact(@trie_fixed_sound F f ps p sh n D V).
Qed.


Import Qz291.
End Qz293.

Module Qz294.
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
Import Qz98 Qz64 Qzac Qzb1 Qzad Qza7 Qz65 Qz66 Qz60 Qza8 Qz28 Qz61 Qz1c Qz73.
Import Qzb2 Qz7f Qzc Qz10 Qzc8 Qz80 Qzc7.
Section RowPrice.
Context {F:Type}.
Variable price:N.
Hypothesis Paid:@fine_budget F statement_steps (snd witness_loop) price.









End RowPrice.
End Qz294.

Module Qz295.
Import Base.
Import string.
Import mlstring.
Import Qz27b Qzc8 Qzc7 Qz201 Qzca Qz60 Qzb7 Qz80 Qz7f Qzc.
Open Scope N_scope.
Definition witness_length_callers:=length_callers++map strlit ["_decode_step";"_resolve_step"].
Definition witness_length_table:=fold_left reprice_traversal witness_length_callers (install_length (affine_prices 2)).




Definition byte_witness_row:=5334572230366779640103550790730713866209484616862376.


Local Opaque witness_length_table normal_lookup normal_quote byte_witness_row.



Import words.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz294 Qzcb Qz3 Qz63 Qz61 Qz18 Qzb5 Qz10 Qzb6.




Definition byte_witness_body:=66731156260092894739068376101697575665193558036470247822701.
End Qz295.

Module Qz296.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qzc7 Qzb5 Qzb6.
Section Decoder.
Context {F:Type} (body_price:N).
Hypothesis Decoder:forall (s:state 64 F) hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
work_at s (function_body guestFn__decode_witness_node_body) body_price.
Definition priced_mpt := 2+(2+(1+(4+(body_price+mpt_handler_work))+2)).


Definition priced_node := 1+(2+(2+(2+(1+((5+(priced_mpt+10))+10))))).




End Decoder.
End Qz296.

Module Qz297.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz295 Qz296 Qz195 Qz196 Qz19c Qz19b Qzc7 Qz80 Qz61 Qzcb Qz63 Qz3 Qz5.
Open Scope N_scope.
Local Opaque guest_table.










Import Qz27b Qz201.
Definition account_callers:=map strlit ["decode_account_from_leaf";"ws_get_account_optional";"ws_storage_root_of";
"get_pre_state_account_optional";"get_pre_tx_account";"idx_start_account"].
Definition account_price_table:=fold_left reprice_traversal account_callers witness_length_table.





Local Opaque account_price_table witness_length_table normal_lookup
declaration_work priced_node byte_witness_body.
End Qz297.

Module Qz298.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Definition pre_storage_overhead := 19906518464874900118980764669613737840758.


Definition pre_storage_work := pre_storage_overhead+storage_read_work.
End Qz298.

Module Qz299.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz298.




Definition storage_index_overhead := 19906518464874900118187554684646653322836.




Definition storage_index_work := storage_index_overhead+pre_storage_work.
End Qz299.

Module Qz29a.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import Ast.
Import Qz297 Qz299 Qz298 Qz19d Qz195 Qz196 Qz19b Qz19c Qz295 Qzc8 Qzc7 Qz3 Qz5.
Open Scope N_scope.
Definition mapped_read_price:=66731173110567081228068151496003115873348566579585942645787.


Local Opaque mapped_read_price guest_table affine_prices path_price normal_lookup.


Definition mapped_index_price:=storage_index_overhead+(pre_storage_overhead+mapped_read_price).
End Qz29a.

Module Qz29b.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz1b6 Qz13b Qzc8 Qzc7 Qz80 Qzb Qzcf Qzc Qz7f Qz76 Qz3 Qz5.
Open Scope N_scope.
Import Qzb7.
Import Qz299 Qz81 Qz1dc.
Definition builder_helpers := map strlit ["htab_item";"st_le32";"st_le64";"memcpy";"htab_find_leaf";"memeq";
"htab_get";"trap_with";"alloc";"htab_grow";"htab_new_node";"htab_new_leaf";
"htab_first_diff";"htab_new_internal";"htab_set";"record_pre_state_read";"heap_mark";"memzero";
"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"heap_release";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";
"scratch_mark";"scratch_release";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item_total_unchecked";
"rlp_list_to_slices";"rlp_item";"decode_account_from_leaf";"ws_get_account_optional";"get_pre_tx_account";"idx_start_account";
"u256_eq";"htab_new";"lst_new";"bal_ensure_account";"lst_push";"lst_upsert_idx";
"add_balance_change";"bal_list_remove_idx";"bal_remove_change";"add_nonce_change";"sk_make";"nodedb_lookup";
"ws_get_code";"get_code";"add_code_change";"add_storage_write";"htab_del";"remove_storage_write"].
Definition builder_table := fold_left add_with_ticks builder_helpers (affine_prices 2).
Definition builder_calls f := if decide (f=strlit "idx_start_storage") then Some storage_index_work else normal_lookup builder_table f.
Definition builder_quote := counted_quote builder_calls 2 (function_body guestFn_update_builder_from_tx).
Import panSem.
Import Qz63 Qz195 Qz18.
Definition builder_work := 13466609398749234128129069229985577902073243865605993752136188641582344820794635952624760536883848892487390.
Example checked_builder_work : builder_quote=Some builder_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table counted_quote normal_lookup builder_table builder_work storage_index_work.
Definition builder_table_sound {F}:@normal_env F (normal_lookup builder_table):=
fold_property add_with_ticks (fun m=>@normal_env F (normal_lookup m)) (@add_with_ticks_sound F)
builder_helpers (affine_prices 2) (@affine_prices_sound F 2).
End Qz29b.

Module Qz29c.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzfc Qze3 Qze0 Qz81 Qz173 Qz174 Qz175 Qzf7 Qz1c7 Qz3 Qz5 Qzc Qz10 Qz11 Qz73 Qzf0 Qz167 Qz18.
Open Scope N_scope.
Definition merge_call:prog 64:=Call (Some(None,None)) (strlit "incorporate_tx_into_block") [].
Definition merge_body:=function_body guestFn_incorporate_tx_into_block.
Definition merge_mark (p:prog 64):=match p with Seq (Call _ f _) _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition after_merge:=match prefix_target merge_mark [] gross_decl with Some(Seq _ b)=>b|_=>Skip end.
Definition before_merge:=before_mark merge_mark gross_decl.
Example merge_path:prefix_target merge_mark [] gross_decl=Some(Seq merge_call after_merge).
Proof. reflexivity. Qed.

Definition merge_from {F} (settlement entry:state 64 F):=reached gross_decl settlement merge_body entry /\ exists caller,
caller_path merge_mark (Seq merge_call after_merge) caller gross_decl settlement /\
globals entry=globals caller.
End Qz29c.

Module Qz29d.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz175 Qz29c Qz1b7 Qz106 Qzc7 Qzb7 Qz80 Qzb Qz173 Qz174 Qz1c2 Qz1c7 Qz18 Qzc Qz10 Qz3 Qzf7 Qz81.
Open Scope N_scope.
Definition helper_lookup (first second:summary_map) f:=match normal_lookup first f with
|Some n=>Some n|None=>normal_lookup second f end.



Definition prepare_price:=28116707968251753412722821994031952502502221301507882013254952.
Definition settle_price:=105255009181132128823045249672994747969344837156524801492451429387648609943807322.
Definition transaction_overhead:=prepare_price+settle_price+32.


Lemma helper_lookup_sound {F} a b:@normal_env F (normal_lookup a) -> @normal_env F (normal_lookup b) ->
@normal_env F (helper_lookup a b).
Proof. intros A B f ps p sh n D Q;unfold helper_lookup in Q;destruct(normal_lookup a f) eqn:L;
[injection Q as <-;exact(A _ _ _ _ _ D L)|exact(B _ _ _ _ _ D Q)]. Qed.
Local Opaque sender_table hash_precompile_table normal_lookup.
Definition tx_helpers_sound {F}:=@helper_lookup_sound F _ _ (@sender_table_sound F) (@hash_precompile_sound F).
Import Qz7f Qz1 Qzd4.







Definition message_and_merge_at {F} (s:state 64 F) (message merge:N):Prop:=
exists (entry done_ settlement combine final:state 64 F) out gas left bank result,
reached tx_body s (function_body guestFn_process_message_call) entry /\ mapped entry /\ evaluate(function_body guestFn_process_message_call,entry)=(Some(panSem.Return(ValWord out)),done_) /\
source_work statement_steps (function_body guestFn_process_message_call) entry=Some message /\
has_word settlement (strlit "gas") gas /\ gas_cell done_ out 0=panSem.Word left /\
gas_cell done_ out 56=panSem.Word bank /\ eval settlement gross_used=Some(ValWord(gas-left-bank)%w) /\
reached tx_body s gross_decl settlement /\ globals settlement=globals done_ /\ merge_from settlement combine /\ mapped settlement /\ mapped combine /\ evaluate(merge_body,combine)=(Some(panSem.Return result),final) /\ source_work statement_steps merge_body combine=Some merge.

Definition message_and_merge {F} message merge := exists s:state 64 F,message_and_merge_at s message merge.
End Qz29d.

Module Qz29e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzb Qz3 Qz5 Qz18 Qz7f Qz12.
Open Scope N_scope.

Import Qz63 Qzcb Qz80.
Import Qzcc.
Import Ast.
Import Qzcd Qz76 Qzc8 Qzc7.
Import Qz195 Qz61 Qzb5.
Local Opaque guest_table.
Import Qz196 Qz19b.
Import Qz19c.
Import Qz19d.
Import Qz81 Qz1dc Qzb7.
Section OrderedCounter.
Context {F:Type}.
Variable allow:mlstring->bool.
Hypothesis effects:@arena_env F allow.






End OrderedCounter.
End Qz29e.

Module Qz29f.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qzb Qz1 Qz2 Qz26 Qz6 Qz29 Qz2a Qz7f Qz18 Qz80 Qz10 Qzc Qz12.
Open Scope N_scope.

Import Qz81 Qz1dc Qzb7.
Import string.
Import mlstring.
Definition scan_keys (g:exp 64) := match g with
| Cmp Less (Var Local i) (Var Local upper)=>Some(i,upper)
| _=>None end.
Fixpoint scan_extra (limit:mlstring->mlstring->option N) callee depth g b : option N :=
match depth with
| O=>None
| S d=>match scan_keys g,normal_quote_using (scan_extra limit callee d) callee b with
| Some(i,upper),Some n=>match limit i upper,nested_stride i b with
| Some cap,Some 1=>if cap <? dimword 64 then Some((statement_steps(While g b)+n)*cap) else None
| _,_=>None end
| _,_=>None end end.
Definition scan_quote limit callee depth := normal_quote_using (scan_extra limit callee depth) callee.
Definition scan_range {F} (valid:prog 64->state 64 F->Prop) limit g b :=forall i upper cap,
scan_keys g=Some(i,upper) -> limit i upper=Some cap -> forall s v,
mapped s -> valid (While g b) s -> eval s g=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s i w /\ w2n w<cap.



Import Qz29e Qz63 Qz76.


Fixpoint program_ranges {F} (valid:prog 64 -> state 64 F -> Prop) limit (p:prog 64) : Prop :=
match p with
| While g b=>scan_range valid limit g b /\ program_ranges valid limit b
| Seq a b|If _ a b=>program_ranges valid limit a /\ program_ranges valid limit b
| Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call (Some(_,Some(_,(_,b)))) _ _=>program_ranges valid limit b
| _=>True end.
End Qz29f.
