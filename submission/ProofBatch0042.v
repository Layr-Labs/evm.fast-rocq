From Candidate Require Import ProofBatch0008 ProofBatch0040 ProofBatch0019 ProofBatch0041 ProofBatch0020 ProofBatch0000 ProofBatch0014 ProofBatch0024 ProofBatch0004 ProofBatch0015 ProofBatch0025 ProofBatch0009 ProofBatch0027 ProofBatch0022 ProofBatch0005 ProofBatch0028 ProofBatch0035 ProofBatch0012 ProofBatch0018 ProofBatch0034 ProofBatch0016 ProofBatch0023 ProofBatch0017 ProofBatch0021 ProofBatch0010 ProofBatch0007 ProofBatch0003 ProofBatch0026 ProofBatch0001 ProofBatch0036 ProofBatch0038 ProofBatch0011 ProofBatch0006 ProofBatch0037 ProofBatch0029 ProofBatch0031 ProofBatch0030 ProofBatch0032 ProofBatch0033 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.

Module Qz780.
Import Base.
Import string.
Import mlstring.
Import Qz116 Qz6c2 Qz6c7 Qz6c8 Qz6c4 Qz26e Qz748 Qz29b Qz751 Qz73f Qz77f Qz6dc Qz71c.
Open Scope N_scope.

Definition grant_driver_price credit := 9+(4+ordered_row)*credit.
Definition grant_block_work message transaction :=
block_work_total(window_block_sites running_set_price unit_root_price transaction
(remaining_prices message incorporation_work counted_access_price running_state_root)).
Definition quote_grant_block credit :=
match normal_lookup(message_table_at(grant_driver_price credit))(strlit "process_message_call") with
| None => None
| Some message =>
match transaction_cost message incorporation_work with
| None => None
| Some transaction => Some(grant_block_work message transaction)
end
end.
Definition quote_grant_score credit :=
option_map (capped_header_block_score running_set_price unit_root_price) (quote_grant_block credit).
(* For a singleton root the reflected potential adds at most two to the initial grant. *)
Definition regular_root_credit:N:=N.max 16777216 30000000+2.
End Qz780.

Module Qz781.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Import Qz479 Qz2ef.
Definition driver_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq frame_loop driver_return.
End Qz781.

Module Qz782.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e Qz256 Qz255 Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz206 Qz37a.
Import Qz479 Qz2ef.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz0 Qz15 Qzd Qz1e Qzaf Qz1d0 Qz233 Qz246 Qz268 Qz26c Qz26a.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz26e Qz26d Qz208 Qz26f Qz270 Qz262 Qz264 Qzf.
Import Qz271 Qz272 Qz299 Qz29a.
Import Qz29b Qz2a0.
Import Qz2b4 Qz2b3 Qz2b5 Qz2b0 Qz2ab.
Import Qz2b6 Qz2b7.
Import Qz2ad Qz2ac Qz144 Qz29d Qz1e2.
Import Qz116 Qz2c5 Qz1fc Qz285 Qz298.
Import words.
Import Qz207 Qz206 Qz2d3 Qz2d6 Qz12c Qzf6 Qz6f Qzfc Qz1d0 Qz70 Qzbf.
Import Qz2db.
Import Qz2dc Qz352.
Import Qz2e4 Qz35b Qz368 Qz364.
Import Qz36a Qz119 Qz145 Qz18d Qz104.
Import Qz781 Qz479 Qz379.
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
End Qz782.

Module Qz783.
Import Base.
Import Qz780.
Open Scope N_scope.







Import Qz782.

Definition word_grant_literal:N:=2945228945191193617615710952465674043705812926477597500488509384424935014148916843811971614573292566335692666268673211068103536868509642123247014383858046342411.

Theorem word_grant_quote_checked:
quote_grant_score word_root_cap=Some word_grant_literal.
Proof. vm_compute;reflexivity. Qed.
End Qz783.

Module Qz784.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qz221 Qz222 Qz223 Qzeb Qz6f Qz15 Qz26 Qzf Qz233 Qz244 Qz0.
Import Qz783 Qz245.
Open Scope N_scope.

(** The covered inputs of the challenge, with a bound on the source run. *)
Definition covered_runs (P:_ -> _ -> Prop) : Prop :=
forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> P input out.
Definition covered_work work : Prop := covered_runs (fun input out=>input_work_budget input out work).



(** The number k names a bound on the source work through the old prices.  No
    certificate at k is claimed, so the prices of the backend stay open. *)
Definition Indexed (k:N) : Prop := exists work,half_native work=k /\ covered_work work.

(** Same premise as half_native_certificate. *)



(** Reading the bound back. *)




Lemma work_budget_mono input out v w : v<=w -> input_work_budget input out v -> input_work_budget input out w.
Proof.
intros le bound ctxt s0 k res t work D I E O W.
exact (N.le_trans _ _ _ (bound ctxt s0 k res t work D I E O W) le).
Qed.



(** The two bounds behind the present score. *)













(** The last step, for any prices: a backend turns a bound on the source run
    into a certificate at its own price of that bound. *)









(** The old prices are one instance. *)
End Qz784.

Module Qz785.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz489 Qz488 Qza1 Qz1d0 Qz1dd Qz30f Qzf Qzd.
Import Qz5cd Qz343.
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
End Qz785.

Module Qz786.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz505 Qz37b Qz785 Qz489 Qz483 Qz487 Qz30f.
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
End Qz786.

Module Qz787.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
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
(forall s p ls rt,reached root start site s ->Qz1d0.entry_call s f args p ls rt ->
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
End Qz787.

Module Qz788.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzf Qz1e Qzed Qz382 Qz9a Qzaf Qz2e9 Qz2c8 Qz136 Qzb.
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
Import Qzb0 Qz8a Qz4f8.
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
End Qz788.

Module Qz789.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e Qz2d1 Qz2ce Qz1e Qz2c6 Qz2bb Qz25c.
Import Qz4f8 Qz2d2 Qz788 Qz2d0.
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
End Qz789.

Module Qz78a.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Lemma singleton_root_frame {F}(s t:state 64 F) ev rec:memory_globals t=memory_globals s ->singleton_root s ev rec ->singleton_root t ev rec.
Proof. intros Eq R;apply single_root_credit;apply(root_credit_frame s t ev rec word_root_cap Eq),single_root_credit,R. Qed.
End Qz78a.

Module Qz78b.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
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
Qz1d0.entry_call s f xs p ls rt ->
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
End Qz78b.

Module Qz78c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz128 Qz136 Qz37e Qz1e2.
Import Qz37f Qz2d4 Qza1 Qz377.
Import list.
Import Qz1e Qz380 Qz471 Qz2d0.
Import Qz33d.
Import Qz18f Qz18e.
Import Qz473 Qz475.
Import Qz478 Qz477 Qz472.
Import Qz33e Qz459 Qz1e3 Qz207 Qz37a.
Import Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qza1 Qza0 Qz8a.

Import Qz483.
Import Qz37d Qz257 Qz256 Qz1de Qz255 Qz476.
Import Qz484 Qz479 Qz206 Qzfa Qz200.
Import Qz485 Qz486.

Import Qz487.
Import Qz488.
Import Qz48c.
Import Qz48d.
Import Qz48e Qz48f.
Import Qz490 Qz492.
Import Qz352 Qz2dc.
Import Qz35c Qz2da Qz12a Qz190 Qz357 Qz2e6 Qz36b Qz136 Qz9c Qzc4 Qz36a.
Import lemmas.
Import Qz496 Qz12b.
Import Qz498 Qz499 Qz2d9 Qz2d7 Qz472.
Import Qz49a.
Import Qz49c.
Import Qz4a5 Qz37d Qz378.
Import Qz258 Qz4a6 ProtectedGlobal Qz4a7 Qz359 Qz35e Qz1d2 Qz358 Qza1 Qz36a Qz2dd.
Import Qz362 Qz201 Qz35d Qz360.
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
End Qz78c.

Module Qz78d.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Qz78b Qz4a7 Qz4aa Qz4a8 Qz360 Qz78c Qz1c4 Qz136 Qz9d Qz9c Qz1e6.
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
End Qz78d.

Module Qz78e.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz489 Qz488 Qza1 Qz1d0 Qz1dd Qz30f Qzf Qzd.
Import Qz785 Qz5cd Qz343.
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
End Qz78e.

Module Qz78f.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz785 Qz248 Qz257 Qz37d Qz256 Qza1 Qza2 Qz78e Qz505.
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
End Qz78f.

Module Qz790.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Qz78f Qz785 Qz78e Qz505 Qza2 Qz78b Qz487.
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
End Qz790.

Module Qz791.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz785 Qz248 Qz257 Qz37d Qz256 Qza1 Qza2 Qz78e Qz505.
Import words.
Import asm.
Import panLang.
Import Qz3ba Qzc4.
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
End Qz791.

Module Qz792.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz1e6 Qz48a Qz48b Qz9c Qz4ab Qz4ac Qz1d6 Qz2e6.
Import list.
Import Qz78f Qz785 Qz78e Qz505 Qza2 Qz78b Qz487.
Import Qz3ba Qz791 Qz78d Qz790 Qz5cd Qz341 Qz4b0.
Lemma spill_reset_exact p:spill_reset p=true ->p=clear_root_spill.
Proof.
intro H;unfold spill_reset in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & I) & W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
















Local Opaque guest_table depth_prepare depth_helper_analysis.
End Qz792.

Module Qz793.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz789 Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Definition save_state_usage:prog 64:=Store (gas_addr(strlit "ev")200)(Var Local(strlit "used")).
Definition save_reservoir:prog 64:=Store (increment(strlit "msg")(n2w 48))(gas_load(strlit "ev")72).
Import asm.
Import panLang.
Definition usage_store(p:prog 64):=match p with Store(Op Add [Var Global e;Const i])(Var Local used)=>
bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition reservoir_store(p:prog 64):=match p with Store(Op Add [Var Local m;Const i])(panLang.Load One(Op Add [Var Global e;Const j]))=>
bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition direct_prepare p:=pure_statement p ||(usage_store p ||spill_reset p ||reservoir_store p).
Import Qz792.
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
End Qz793.

Module Qz794.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz8e Qz248 Qz459 Qz509.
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
+ match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
Qed.
End LocalReach.
End Qz794.

Module Qz795.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qzf Qz248 Qz3ba.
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
End Qz795.

Module Qz796.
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
Import Qzd Qzf Qzb Qz14 Qz20 Qz1e Qz7b Qz7c Qz22 Qz11 Qz13 Qze Qz1f.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qzee Qz77 Qz25 Qz71 Qz73 Qz8d Qz84 Qzed.

Import Qz122 Qzf6 Qz127 Qz117 Qz116 Qz6f Qzeb Qzfc.
Import Qz99 Qzb0 Qza8 Qzc4 Qz9c.
Import Qz9d Qzb4.
Import Qz129.
Local Opaque evaluate.
Import Qz12a.


Import Qz12b.

Import Qz12c Qz96 Qz9a Qzaf Qzd7 Qz135 Qz8e Qzbf.
Import alignment.
Local Opaque guest_table.

Import Qz136.

Import Qz18e Qz2d1 Qz1e Qz2c6 Qz25c.
Import Qz2bb Qz2ce Qzd9 Qz788 Qz2d2 Qz2d0 Qzed Qz2e9 Qz25f Qz2c8 Qz3f6.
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
End Qz796.

Module Qz797.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzf Qz1d0 Qz1dd Qz163 Qza1 Qza2 Qz1de Qz95 Qz1df Qzb Qz8b Qzed.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz1e0.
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
End Qz797.

Module Qz798.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzf Qz1d0 Qz1dd Qz163 Qza1 Qza2 Qz1de Qz95 Qz1df Qzb Qz8b Qzed.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz1e0.
Import panProps.
Import Qz3eb Qz8e Qz1d6 Qz797 Qz1e.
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
End Qz798.

Module Qz799.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz8e Qz248 Qz459 Qz509.
Import Qz3eb Qzb Qz1d6.
Open Scope N_scope.
Import Qz798.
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
+ match goal with H:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ (child_code _ _ _ _ C Step) Safe More);congruence.
+ eapply IHp;[exact Ok|eapply child_code;eassumption|eapply lexical_extend;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End CheckedStores.
End Qz799.

Module Qz79a.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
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

Import Qz799.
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
End Qz79a.

Module Qz79b.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz8e Qz248 Qz459 Qz509.
Import Qz30f Qz255 Qzd.
Import alignment.
Section WriterRegions.
Variable word_ok:exp 64->exp 64->bool.
Variable byte_ok:exp 64->exp 64->bool.
Variable called:prog 64->funname->bool.
Fixpoint site_writer_check (p:prog 64):bool:=match p with
|Store a e=>word_ok a e|StoreByte a e=>byte_ok a e
|Seq a b|If _ a b=>site_writer_check a &&site_writer_check b
|While _ b|Dec _ _ _ b=>site_writer_check b
|Call(Some(_,Some(_,(_,h)))) f _=>called p f &&site_writer_check h
|Call _ f _=>called p f
|DecCall _ _ f _ b=>called p f &&site_writer_check b
|_=>true end.
Context {F:Type} (root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Root:site_writer_check root=true.
Hypothesis Calls:forall p s f args b ls rt,reached root start p s ->calls_here p f args ->
called p f=true ->Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Lemma writer_site_origin p s:reached root start p s ->site_writer_check p=true \/
exists b en,table_writes_separate b en addr /\reached b en p s.
Proof.
intro R;induction R as[|p s q u At IH Step];[left;exact Root|].
destruct IH as[Q|(b & en & Safe & Inside)];[|right;exists b,en;split;[exact Safe|eapply reached_child;eassumption]].
destruct Step;cbn [site_writer_check] in Q;repeat rewrite Bool.andb_true_iff in Q;try solve[left;intuition].
- destruct(negb _);left;tauto.
- assert(K:called (Call kind f args) f=true) by(destruct kind as[[dst [[tag [key h]]|]]|];cbn [site_writer_check] in Q;tauto || (apply Bool.andb_true_iff in Q;tauto)).
right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|exact K|eassumption]|apply reached_root].
- right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|tauto|eassumption]|apply reached_root].
Qed.
Theorem site_writer_footprint:
(forall a e s dst v,reached root start(Store a e)s ->word_ok a e=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)) ->
(forall a e s dst,reached root start(StoreByte a e)s ->byte_ok a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst) ->
table_writes_separate root start addr.
Proof.
intros Words Bytes;split.
- intros a e s dst v At;destruct(writer_site_origin _ _ At) as[Direct|(b & en & (Child & _) & Site)];[apply(Words _ _ _ _ _ At Direct)|apply(Child _ _ _ _ _ Site)].
- intros a e s dst At;destruct(writer_site_origin _ _ At) as[Direct|(b & en & (_ & Child) & Site)];[apply(Bytes _ _ _ _ At Direct)|apply(Child _ _ _ _ Site)].
Qed.
End WriterRegions.

Definition direct_writer_check word_ok byte_ok (called:funname->bool):=
site_writer_check word_ok byte_ok (fun _=>called).
Definition direct_writer_footprint {F} word_ok byte_ok (called:funname->bool):=
@site_writer_footprint word_ok byte_ok (fun _=>called) F.
End Qz79b.

Module Qz79c.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Definition dispatch_frame_write(p:prog 64):=match p with
|Store(Op Add [Var Global key;Const i]) _=>bool_decide(key=strlit "ev") &&existsb(fun n=>bool_decide(i=n2w n))[48;56;80]
|_=>false end.
Example dispatch_frame_shapes:scalar_store_scope dispatch_frame_write dispatch_member FEMPTY dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_frame_nested:forallb(excluded_entry dispatch_frame_write dispatch_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma dispatch_frame_offset a e:dispatch_frame_write(Store a e)=true ->
exists i,List.In i [48;56;80] /\a=Op Add [Var Global(strlit "ev");Const(n2w i)].
Proof.
intro Q;unfold dispatch_frame_write in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Definition dispatch_mutates f:=existsb(fun g=>bool_decide(f=g))
(List.map strlit ["charge_gas";"charge_state_gas";"compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Definition dispatch_readers:=Eval vm_compute in grow_preparation 12 (List.map strlit ["acct_is_empty";"alloc";"get_delegated_code_address";"is_warm_address";"u256_is_zero"]).
Definition dispatch_reader f:=existsb(fun g=>bool_decide(f=g))dispatch_readers.
Definition any_store(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example dispatch_readers_closed:forallb(excluded_entry any_store dispatch_reader)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition dispatch_direct a e:=dispatch_message_write(Store a e)||dispatch_frame_write(Store a e).




Example dispatch_keeps_ev:keeps_key(strlit "ev")leaves_active dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz79c.

Module Qz79d.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Definition fee_entry f:=bool_decide(f=strlit "charge_gas")||bool_decide(f=strlit "charge_state_gas").
Definition fee_member f:=fee_entry f||bool_decide(f=strlit "add_sat").
Definition fee_store_ok (a e:exp 64):=match a with
|Op Add [Var Global k;Const i]=>bool_decide(k=strlit "ev")&&
existsb(fun n=>bool_decide(i=n2w n))[64;72;184;192]&&scalar_rhs e
|_=>false end.
Definition foreign_fee_store(p:prog 64):=match p with Store a e=>negb(fee_store_ok a e)|StoreByte _ _=>true|_=>false end.
Example fee_store_table:forallb(excluded_entry foreign_fee_store fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma actual_fee_store (a e:exp 64):fee_store_ok a e=true ->
exists i,List.In i [64;72;184;192] /\a=gas_addr(strlit "ev")i /\scalar_rhs e=true.
Proof.
intro Q;unfold fee_store_ok in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Head & Sc);apply Bool.andb_true_iff in Head as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Lemma below_frame_fee_footprint {F}(s:state 64 F) f args b ls rt ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->w2n addr<w2n ev ->fee_entry f=true ->
Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Ev Cells Below Fee Enter;assert(Member:fee_member f=true) by(unfold fee_member;rewrite Fee;reflexivity).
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
assert(B:i<=192) by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia.
- intros a e q dst At;pose proof(excluded_reach _ _ fee_store_table _ en _ q C Region At) as Bad;discriminate Bad.
Qed.

Import Qz79c.
Definition dispatch_data_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma dispatch_writer_classes f:dispatch_mutates f=true ->fee_entry f=true \/dispatch_data_writer f=true.
Proof.
unfold dispatch_mutates,fee_entry,dispatch_data_writer;cbn [List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End Qz79d.

Module Qz79e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Section InitializedHeap.
Variable observe:prog 64->bool.
Hypothesis writers:forallb(excluded_entry observe writer_family)(functions guestAst)=true.
Hypothesis initializers:forallb(excluded_entry observe init_only)(functions guestAst)=true.
Hypothesis first:excludes_site observe init_only first_initializer=true.
Hypothesis root_off:observe Qz15.entry_call=false.
Hypothesis body_off:observe(Seq first_initializer after_mem_init)=false.
Theorem source_selected_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
observe p=true ->reached Qz15.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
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
End Qz79e.

Module Qz79f.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz255 Qz256 Qz13b Qz1d0 Qz459.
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
End Qz79f.

Module Qz7a0.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz255 Qz256 Qz13b Qz1d0 Qz459.
Import Qz79f.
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
End Qz7a0.

Module Qz7a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz79e Qz79a Qz7a0 Qz34e Qz342 Qzb0.
Import panLang.
Definition dispatch_alloc_mark(p:prog 64):=match p with DecCall k One f [Const n] _=>
bool_decide(k=strlit "daddr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=n2w 24)|_=>false end.
Definition dispatch_copy_args:list(exp 64):=[Var Local(strlit "daddr");Var Local(strlit "da");Const(n2w 20)].
Definition dispatch_copy:=Call(Some(None,None))(strlit "memcpy")dispatch_copy_args.
Definition dispatch_copy_mark(p:prog 64):=match p with Call(Some(None,None)) f [Var Local k;Var Local src;Const n]=>
bool_decide(f=strlit "memcpy")&&bool_decide(k=strlit "daddr")&&bool_decide(src=strlit "da")&&bool_decide(n=n2w 20)|_=>false end.
Definition dispatch_copy_rest:=match List.hd Skip(collect_sites dispatch_alloc_mark dispatch_body) with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>Skip end.
Definition dispatch_alloc_tail:=Seq dispatch_copy dispatch_copy_rest.
Definition dispatch_alloc:=DecCall(strlit "daddr") One(strlit "alloc")[Const(n2w 24)]dispatch_alloc_tail.
Definition dispatch_tail_mark(p:prog 64):=match p with Seq c _=>dispatch_copy_mark c|_=>false end.
Example dispatch_copy_parents:sole_parent dispatch_copy_mark dispatch_alloc_tail /\sole_parent dispatch_tail_mark dispatch_alloc.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_alloc_writer_excludes:forallb(excluded_entry dispatch_alloc_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_alloc_init_excludes:forallb(excluded_entry dispatch_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque dispatch_copy_rest.
Lemma dispatch_copy_dst_range {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start dispatch_copy s ->exists dst,has_word s(strlit "daddr")dst /\w2n dst+24<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(recover_sole_parent _ _ _ _ _ (proj1 dispatch_copy_parents) C At eq_refl)as(mid & Visit & Edge).
change(child_run (Seq dispatch_copy dispatch_copy_rest) mid dispatch_copy s) in Edge;inversion Edge;subst.
destruct(recover_sole_parent _ _ _ _ _ (proj2 dispatch_copy_parents) C Visit eq_refl)as(en & Alloc & Step).
pose proof(source_selected_heap dispatch_alloc_mark dispatch_alloc_writer_excludes dispatch_alloc_init_excludes
eq_refl eq_refl eq_refl start en dispatch_alloc M Base eq_refl Alloc) as(hp & Pointer & Lo & Hi & Align).
unfold dispatch_alloc in Step;inversion Step;subst;
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite(path_code _ _ C _ _ Alloc),alloc_lookup_fields in L;destruct(_ && _)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 24) v (path_code _ _ C _ _ Alloc) eq_refl H) as(dst & Old & Space & End & -> & _) end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst)) in Old;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 24:word 64)) with 24 in Space;change(w2n heap_limit) with scratchStart in End;lia.
Qed.
Theorem dispatch_copy_separates_scratch {F}(start s:state 64 F) b ls rt addr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start dispatch_copy s ->
Qz1d0.entry_call s(strlit "memcpy")dispatch_copy_args b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros M Base At (vs & A & L & Tick) Floor;destruct(dispatch_copy_dst_range start s M Base At)as(dst & D & Bound).
cbn [dispatch_copy_args extra.OPT_MMAP eval] in A;rewrite D in A;destruct(FLOOKUP(locals s)(strlit "da")) as[v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(memcpy_reached_writes _ dst 20 addr);try reflexivity;lia.
Qed.
End Qz7a1.

Module Qz7a2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz8e Qz248 Qz459 Qz509.
Import Qz30f Qz255 Qzd.
Import alignment.
Import Qz79b Qz1e3 Qz1e2.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Fixpoint bounded_writers(n:nat)(f:funname):bool:=
if boundary f then true else match n with
|O=>false
|S k=>match FLOOKUP guest_table f with
|Some(_,(body,_))=>direct_writer_check (fun _ _=>false)(fun _ _=>false)(bounded_writers k) body
|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->
boundary f=true ->Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque guest_table guestAst.
Theorem bounded_writers_sound n:forall site s f args b ls rt,reached root start site s ->calls_here site f args ->
bounded_writers n f=true ->Qz1d0.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn [bounded_writers] in Check;
destruct(boundary f) eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Enter).
-
destruct(FLOOKUP guest_table f) as[[ps [body sh]]|] eqn:D in Check;[|discriminate].
pose proof(path_code _ _ Code _ _ At) as Cs.
pose proof Enter as(vs & A & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs D Lookup) as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(direct_writer_footprint (fun _ _=>false)(fun _ _=>false)(bounded_writers n) body _ addr Check).
+ intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape (reached_trans _ _ _ _ _ _ Inside Visit) Call Good Entry).
+ intros a e st dst v Visit Bad;discriminate Bad.
+ intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End Qz7a2.

Module Qz7a3.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Definition dispatch_call_site site f:=if decide(f=strlit "memcpy") then dispatch_copy_mark site else true.


Lemma dispatch_copy_exact site:dispatch_copy_mark site=true ->site=dispatch_copy.
Proof.
intros Q;unfold dispatch_copy_mark in Q;solve_mark_match Q;repeat rewrite Bool.andb_true_iff in Q.
destruct Q as(((Fn & K) & S) & N);apply bool_decide_spec in Fn,K,S,N;subst;reflexivity.
Qed.
Definition dispatch_remaining_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"]).
Lemma dispatch_remaining_class f:dispatch_data_writer f=true ->f<>strlit "memcpy" ->dispatch_remaining_writer f=true.
Proof.
unfold dispatch_data_writer,dispatch_remaining_writer;cbn [List.map existsb];repeat rewrite Bool.orb_true_iff.
intros H Diff;assert(bool_decide(f=strlit "memcpy")<>true) by(intro V;apply bool_decide_spec in V;exact(Diff V));tauto.
Qed.
End Qz7a3.

Module Qz7a4.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Definition account_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["htab_set";"acct_new";"decode_account_from_leaf";"keccak256";"key_to_nibbles";"sk_make"]).
Definition account_queries:=List.map strlit ["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"].
End Qz7a4.

Module Qz7a5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz257 Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz3d4 Qz429 Qz3c6 Qzd5 Qz422.
Local Opaque evaluate guest_table.
Import Qz3d4.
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
End Qz7a5.

Module Qz7a6.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz257 Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz3d4 Qz429 Qz3c6 Qzd5 Qz422.
Local Opaque evaluate guest_table.
Import Qz3d4.
Import SourceSemantics.
Import Qz7a5 Qz45e.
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
End Qz7a6.

Module Qz7a7.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Qz30a Qz30b.
Import Qz466 Qz1e3.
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
End Qz7a7.

Module Qz7a8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qzd Qz248 Qz795.

Definition merge_members:=
Eval vm_compute in grow_preparation 25 [strlit "merge_tx_into_block"].
Definition merge_name f:=existsb(fun member=>bool_decide(f=member))merge_members.
Import finite_map alist.
Import panSem.
Import Qzf Qz1dd Qz1d0 Qz342.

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
End Qz7a8.

Module Qz7a9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qzb Qzaf Qz337 Qz339 Qz33b Qz25e.
Open Scope N_scope.
Local Opaque evaluate.

Definition restore_pair tag :=
Seq (release_call (strlit "scratch_release") (scratch_operand tag))
(release_call (strlit "frame_mem_release") (frame_operand tag)).

Theorem completed_pair_arenas {F} tag (s t:state 64 F) :
code s=guest_table -> guest_arenas s ->
(forall scratch frame, eval s (scratch_operand tag)=Some(ValWord scratch) ->
eval s (frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
evaluate (restore_pair tag,s)=(None,t) -> guest_arenas t.
Proof.
intros Code (hp & fp & sp & (Heap & Fp & Sp) & Order) Marks Run.
unfold restore_pair in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate (release_call (strlit "scratch_release") (scratch_operand tag),s)) as [[r|] u] eqn:First;[discriminate|].
destruct (release_call_effect _ _ _ _ _ scratch_release_decl Code First) as (scratch & ReadS & Scratch & Memory & Locals).
destruct (release_call_effect _ _ _ _ _ frame_release_decl (eq_trans (evaluate_code_invariant _ _ _ _ First) Code) Run)
as (frame & ReadF & Frame & _ & _).
destruct (evaluate_invariants _ _ _ _ First) as (Domain & _ & _ & _ & _ & Structs & _).
rewrite (read_pair_before tag s u Locals Memory Domain Structs) in ReadF.
destruct (Marks _ _ ReadS ReadF) as (End & Align & Safe).
exists hp,frame,scratch;split.
- unfold arena_pointers;rewrite Frame,Scratch,!FLOOKUP_UPDATE;auto.
- unfold ordered_arenas,safe_frame_mark in *;tauto.
Qed.
End Qz7a9.

Module Qz7aa.
Import Base Classical.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import Ast.
Import Qz339 Qz337 Qz7a9.

Definition following_pair tag (p:prog 64):bool :=
match p with
|Call (Some (None,None)) f [x] =>
bool_decide(f=strlit "frame_mem_release") && operand_eq x (frame_operand tag)
|_=>false
end.

Lemma following_pair_sound tag p :
following_pair tag p=true ->p=release_call (strlit "frame_mem_release") (frame_operand tag).
Proof.
destruct p;cbn [following_pair];try discriminate.
destruct o as [[dest handler]|];try discriminate;destruct dest,handler;try discriminate.
destruct l as [|x [|y xs]];try discriminate.
intros H;apply Bool.andb_true_iff in H as [Name Operand].
apply bool_decide_spec in Name;apply operand_identical in Operand;subst;reflexivity.
Qed.

Definition pair_tag a b :=
match preceding_pair a with
|Some tag=>if following_pair tag b then Some tag else None
|None=>None
end.

Lemma pair_tag_sound a b tag:pair_tag a b=Some tag ->Seq a b=restore_pair tag.
Proof.
unfold pair_tag;destruct (preceding_pair a) as [kind|] eqn:First;[|discriminate].
destruct (following_pair kind b) eqn:Second;[|discriminate].
intro E;injection E as <-;rewrite (preceding_checked _ _ First), (following_pair_sound _ _ Second);reflexivity.
Qed.

Definition only_lexical_release f (args:list(exp 64)) :=
if bool_decide(f=strlit "frame_mem_release") then false
else if bool_decide(f=strlit "scratch_release") then
match args with [Var Local key]=>bool_decide(key=strlit "mark")|_=>false end
else true.

Fixpoint complete_pairs (p:prog 64):bool :=
match p with
|Seq a (Seq b tail as rest)=>
match pair_tag a b with Some _=>complete_pairs tail|None=>complete_pairs a && complete_pairs rest end
|Seq a b=>
match pair_tag a b with Some _=>true|None=>complete_pairs a && complete_pairs b end
|While _ b|Dec _ _ _ b=>complete_pairs b
|If _ a b=>complete_pairs a && complete_pairs b
|DecCall _ _ f args b=>only_lexical_release f args && complete_pairs b
|Call (Some (_,Some (_,(_,h)))) f args=>only_lexical_release f args && complete_pairs h
|Call _ f args=>only_lexical_release f args
|_=>true
end.

Example guest_release_pairs_complete :
forallb (fun d=>complete_pairs (fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz7aa.

Module Qz7ab.
Import Base.
Import finite_map alist.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qz1d0 Qz7aa.
Local Opaque guestAst.

Lemma complete_pairs_callee {F} (s:state 64 F) f args body ls sh:
code s=guest_table ->Qz1d0.entry_call s f args body ls sh ->complete_pairs body=true.
Proof.
intros Code (values & Args & Entry & Clock).
unfold lookup_code in Entry;rewrite Code in Entry.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Entry;[injection Entry as <- _ _|discriminate].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in Decl.
rewrite FLOOKUP_FUPDATE_LIST in Decl.
destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate].
injection Decl as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found.
pose proof guest_release_pairs_complete as Checked.
apply forallb_forall with (x:=(f,(ps,(q,rt)))) in Checked;[exact Checked|exact Found].
Qed.
End Qz7ab.

Module Qz7ac.
Import Base.
Import panLang.
Import panSem.
Import Qzf Qz1d0 Qz7aa Qz7ab.

Inductive pair_prefix : prog 64 -> Prop :=
|pair_at_end a b tag:pair_tag a b=Some tag ->pair_prefix(Seq a b)
|pair_before_tail a b tail tag:pair_tag a b=Some tag ->pair_prefix(Seq a(Seq b tail)).

Lemma complete_children {F} p (s:state 64 F) q u:
code s=guest_table ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->complete_pairs q=true.
Proof.
intros C P Prefix Child;destruct Child;try solve[eapply complete_pairs_callee;eassumption].
all: cbn [complete_pairs] in P;try exact P.
all: try solve[apply Bool.andb_true_iff in P;tauto].
all: try match goal with |- complete_pairs ?q=true =>
lazymatch type of P with context[match ?b with Seq _ _=>_ | _=>_ end] => destruct b end;
cbn [complete_pairs] in P;
repeat match type of P with context[match pair_tag ?a ?b with _=>_ end] =>
destruct(pair_tag a b) eqn:Tag;[exfalso;apply Prefix;first[eapply pair_at_end;exact Tag|eapply pair_before_tail;exact Tag]|] end;
apply Bool.andb_true_iff in P;tauto end.
all: try solve[destruct(negb _);apply Bool.andb_true_iff in P;tauto].
Qed.
End Qz7ac.

Module Qz7ad.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz7aa Qz7ac Qz7a9 Qz339 Qz337.
Local Opaque evaluate.

Definition scratch_restore tag:=release_call (strlit "scratch_release") (scratch_operand tag).
Definition frame_restore tag:=release_call (strlit "frame_mem_release") (frame_operand tag).

Lemma paired_prefix_forms p : pair_prefix p ->
exists tag, p=Seq (scratch_restore tag) (frame_restore tag) \/
exists tail,p=Seq (scratch_restore tag) (Seq (frame_restore tag) tail).
Proof.
intros [a b tag Match|a b tail tag Match];exists tag;pose proof(pair_tag_sound _ _ _ Match) as E.
- left;exact E.
- right;exists tail;unfold restore_pair in E;injection E as -> ->;reflexivity.
Qed.

Lemma release_child_is_body {F} f arg (s u:state 64 F) q :
child_run (release_call f arg) s q u ->
exists ls sh,Qz1d0.entry_call s f [arg] q ls sh.
Proof. intro Edge;inversion Edge;subst;eexists; eexists;eassumption. Qed.

Lemma seq_child_cases {F} a b (s u:state 64 F) q :
child_run (Seq a b) s q u -> (q=a /\ u=s) \/ (q=b /\ evaluate(a,s)=(None,u)).
Proof. intro Edge;inversion Edge;subst;auto. Qed.

Lemma pair_tag_canonical tag:
pair_tag (scratch_restore tag) (frame_restore tag)=Some tag.
Proof. destruct tag;reflexivity. Qed.
End Qz7ad.

Module Qz7ae.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz34e Qz310 Qz342 Qzf Qz15 Qz7ad Qz339.

Definition system_scratch_site p:=match preceding_pair p with Some system_pair=>true|_=>false end.
Definition system_frame_pair_site:=immediate_mark system_scratch_site.
Definition system_copy_parent_site:=immediate_mark system_frame_pair_site.
Definition system_frame_pair:=List.hd panLang.Skip (guest_sites system_frame_pair_site Qz15.entry_call).
Definition system_copy_then_pair:=List.hd panLang.Skip (guest_sites system_copy_parent_site Qz15.entry_call).
Definition system_return_copy:=match system_copy_then_pair with Seq p _=>p|_=>panLang.Skip end.
Example system_pair_ancestry:
sole_parent system_scratch_site system_frame_pair /\
sole_parent system_frame_pair_site system_copy_then_pair.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_copy_pair_shape:
system_copy_then_pair=Seq system_return_copy system_frame_pair.
Proof. reflexivity. Qed.
End Qz7ae.

Module Qz7af.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz34e Qz310 Qz342 Qzf Qz15 Qz7ad Qz339.

Import Qz7ae.
Definition system_copy_len_site:=immediate_mark system_copy_parent_site.
Definition system_guard_site:=immediate_mark system_copy_len_site.
Definition system_guard_seq_site:=immediate_mark system_guard_site.
Definition system_mark_site:=immediate_mark system_guard_seq_site.
Definition system_len_dec:=List.hd panLang.Skip (guest_sites system_copy_len_site Qz15.entry_call).
Definition system_mark_guard:=List.hd panLang.Skip (guest_sites system_guard_site Qz15.entry_call).
Definition system_guard_seq:=List.hd panLang.Skip (guest_sites system_guard_seq_site Qz15.entry_call).
Definition system_mark_dec:=List.hd panLang.Skip (guest_sites system_mark_site Qz15.entry_call).

Example system_mark_ancestry:
sole_parent system_copy_parent_site system_len_dec /\
sole_parent system_copy_len_site system_mark_guard /\
sole_parent system_guard_site system_guard_seq /\
sole_parent system_guard_seq_site system_mark_dec.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz7af.

Module Qz7b0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import Qz34e Qz310 Qz342 Qzf Qz15 Qz7ad Qz339.

Import Qz7ae.
Import Qz7af.

Definition system_incorporate_site:=immediate_mark system_mark_site.
Definition system_out_tail_site:=immediate_mark system_incorporate_site.
Definition system_out_bind_site:=immediate_mark system_out_tail_site.
Definition system_incorporate_then_mark:=List.hd panLang.Skip (guest_sites system_incorporate_site Qz15.entry_call).
Definition system_out_tail:=List.hd panLang.Skip (guest_sites system_out_tail_site Qz15.entry_call).
Definition system_out_bind:=List.hd panLang.Skip (guest_sites system_out_bind_site Qz15.entry_call).

Example system_output_ancestry:
sole_parent system_mark_site system_incorporate_then_mark /\
sole_parent system_incorporate_site system_out_tail /\
sole_parent system_out_tail_site system_out_bind.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition system_incorporate_call:prog 64:=panLang.Call(Some(None,None))(strlit "incorporate_tx_into_block")[].
Example system_incorporate_shape:system_incorporate_then_mark=Seq system_incorporate_call system_mark_dec.
Proof. vm_compute;reflexivity. Qed.
Example system_tail_shape:system_out_tail=Seq panLang.Skip system_incorporate_then_mark.
Proof. vm_compute;reflexivity. Qed.
Example system_binding_shape:
exists args,system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")args system_out_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
End Qz7b0.

Module Qz7b1.
Import Base.
Import finite_map.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1e2 Qzc7 Qz137 Qz136 Qz7b0.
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
End Qz7b1.

Module Qz7b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz256 Qz255 Qz3c6 Qz248 Qz795 Qz7a8 Qz7b1 Qz7b0 Qz1e3.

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
End Qz7b2.

Module Qz7b3.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qzf Qz8e Qz339.

Definition output_call key f:bool:=
bool_decide(key=strlit "out") && bool_decide(f=strlit "process_message_call").
Definition output_release (p:prog 64):bool:=
match preceding_pair p with Some system_pair|Some transaction_pair=>true|_=>false end.
Definition keep_output key flag:=negb(bool_decide(key=strlit "out")) && flag.
Definition output_after_call key f flag:=output_call key f || keep_output key flag.
Definition output_after_stmt p flag:=framed(strlit "out")p && flag.

Fixpoint output_flow (flag:bool) (p:prog 64):bool:=
(negb(output_release p) || flag) &&
match p with
|Seq a b=>output_flow flag a && output_flow (output_after_stmt a flag)b
|If _ a b=>output_flow flag a && output_flow flag b
|While _ b=>output_flow (output_after_stmt b flag)b
|Dec key _ _ b=>output_flow (keep_output key flag)b
|DecCall key _ f _ b=>output_flow (output_after_call key f flag)b
|Call(Some(_,Some(_,(_,h)))) _ _=>output_flow false h
|_=>true end.

Example output_flows_checked:forallb(fun d=>output_flow false (fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz7b3.

Module Qz7b4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qzf Qz15 Qz7b3 Qz7ae Qz5d7 Qz30a Qz306 Qz30c Qz5d5 Qz248 Qz5d1 Qz5d8.

Definition output_tail_floor_check p:=
check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_fork_routine p.
Fixpoint checked_output_tails (p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>checked_output_tails a && checked_output_tails b
|DecCall key _ f _ b=>(negb(output_call key f) || output_tail_floor_check b) && checked_output_tails b
|Dec _ _ _ b|While _ b|Call (Some(_,Some(_,(_,b)))) _ _=>checked_output_tails b
|_=>true end.
Example caller_output_tails_checked:
forallb(fun d=>checked_output_tails (fst(snd(snd d)))) (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition output_retention_observer(p:prog 64):bool:=
output_release p || match p with
|If (Cmp _ _ (Var Local key)) _ _=>bool_decide(key=strlit "system_ret_n")
|_=>false end.
Example output_retention_observer_checked:
output_retention_observer system_return_copy=true /\
forallb(excluded_entry output_retention_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import finite_map alist.
Import panSem.
Import Qz1d0 Qz1dd.
Local Opaque guestAst guest_table.

Lemma checked_output_tail_table (ds:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body rt:
forallb(fun d=>checked_output_tails(fst(snd(snd d)))) ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds) f=Some(ps,(body,rt)) ->checked_output_tails body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [value|] eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma caller_tail_body {F} (s:state 64 F) tab f args p ls sh:
(forall name ps body rt,FLOOKUP tab name=Some(ps,(body,rt)) ->checked_output_tails body=true) ->
code s=tab ->Qz1d0.entry_call s f args p ls sh ->checked_output_tails p=true.
Proof.
intros All C (vs & Args & L & Time);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP tab f) as [[ps [p0 rt]]|] eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as <- _ _|discriminate].
exact(All f ps p0 rt D).
Qed.
Lemma reached_output_tails_checked {F} root (start s:state 64 F) p:
code start=guest_table ->checked_output_tails root=true ->
reached root start p s ->checked_output_tails p=true.
Proof.
intros C Initial At;induction At;[exact Initial|].
pose proof(path_code _ _ C _ _ At) as Code;destruct H;cbn [checked_output_tails] in IHAt;try exact IHAt.
all:try solve[apply Bool.andb_true_iff in IHAt;tauto].
all:try solve[destruct(negb _);apply Bool.andb_true_iff in IHAt;tauto].
all: eapply(caller_tail_body s guest_table);[|exact Code|eassumption].
all: exact(fun name ps body rt=>checked_output_tail_table (functions guestAst) name ps body rt caller_output_tails_checked).
Qed.
End Qz7b4.

Module Qz7b5.
Import Base Classical.
Import string.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzb Qz8e Qz339 Qz7ad Qz7b3 Qz348 Qz1d0 Qz1dd Qz15 Qz30c Qz1e2 Qz8a Qz1d6.
Import Qz7b4.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate message_wrapper.

Lemma output_table_flow (ds:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body rt:
forallb(fun d=>output_flow false (fst(snd(snd d)))) ds=true ->
FLOOKUP(FUPDATE_LIST FEMPTY ds)f=Some(ps,(body,rt)) ->output_flow false body=true.
Proof.
intros All L;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [value|] eqn:D;[|discriminate].
injection L as ->;apply ALOOKUP_In,List.in_rev in D.
rewrite forallb_forall in All;exact(All _ D).
Qed.
Lemma output_body_in_table {F} tab (s:state 64 F) f args body ls sh:
(forall name ps p rt,FLOOKUP tab name=Some(ps,(p,rt)) ->output_flow false p=true) ->
code s=tab ->Qz1d0.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
intros Bodies C (vs & Args & Look & Time);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP tab f) as [[ps [p rt]]|] eqn:L;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as <- _ _|discriminate].
exact(Bodies f ps p rt L).
Qed.

Lemma output_flow_body {F} (s:state 64 F) f args body ls sh:
code s=guest_table ->Qz1d0.entry_call s f args body ls sh ->output_flow false body=true.
Proof.
apply(output_body_in_table guest_table s f args body ls sh).
exact(fun name ps p rt=>output_table_flow (functions guestAst) name ps p rt output_flows_checked).
Qed.
Local Transparent message_wrapper.
Example output_wrapper_decl:
FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque message_wrapper.

Section Output.
Context {F:Type} (root:prog 64) (start:state 64 F).


Definition output_trace flag p (s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
has_word s(strlit "out")ptr /\reached root start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=guest_table /\globals caller=globals returned /\output_tail_floor_check tail=true /\
reached tail caller p s.




Definition output_binding ptr (returned:state 64 F) tail caller:Prop:=
exists callsite args sh,reached root start (DecCall(strlit "out") sh (strlit "process_message_call") args tail)callsite /\
caller=set_var(strlit "out")(ValWord ptr)(set_locals(locals callsite)returned).
Definition bound_output_trace flag p (s:state 64 F):=
flag=true ->exists ptr entry returned tail caller,
has_word s(strlit "out")ptr /\reached root start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord ptr)),returned) /\clock s<=clock returned /\
code caller=guest_table /\globals caller=globals returned /\output_tail_floor_check tail=true /\
reached tail caller p s /\output_binding ptr returned tail caller.

Lemma bound_output_trace_transport flag p q (s t:state 64 F):
FLOOKUP(locals t)(strlit "out")=FLOOKUP(locals s)(strlit "out") ->
child_run p s q t ->bound_output_trace flag p s ->bound_output_trace flag q t.
Proof.
intros Keep Edge H Q;destruct(H Q) as(ptr & en & ret & tail & caller & Out & At & Run & Earlier & C & G & Tail & Trace & Binding).
pose proof(child_clock_bound _ _ _ _ Edge) as Time.
exists ptr,en,ret,tail,caller;repeat split;try assumption.
- unfold has_word;congruence.
- lia.
- exact(reached_child _ _ _ _ _ _ Trace Edge).
Qed.

Lemma bound_output_trace_reached:
code start=guest_table ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\bound_output_trace flag p s.
Proof.
intros C Root RootTail p s Path;induction Path.
- exists false;split;[exact Root|intros H;discriminate H].
- destruct IHPath as (flag & Checked & Origin).
pose proof(path_code _ _ C _ _ Path) as Code.
pose proof H as Edge.
pose proof(reached_output_tails_checked _ _ _ _ C RootTail Path) as TailCheck.
destruct H;cbn [output_flow] in Checked;apply Bool.andb_true_iff in Checked as [_ Rest].
+ exists(keep_output x flag);split;[exact Rest|].
intro Good;unfold keep_output in Good;apply Bool.andb_true_iff in Good as [Key Known].
eapply(bound_output_trace_transport flag _ _ s (set_var x val s));[|exact Edge|exact Origin|exact Known].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=strlit "out")) as[->|];[discriminate Key|reflexivity].
+ exists flag;apply Bool.andb_true_iff in Rest as [Left _];split;[exact Left|].
exact(bound_output_trace_transport flag _ _ s s eq_refl Edge Origin).
+ exists(output_after_stmt p flag);apply Bool.andb_true_iff in Rest as [_ Rest];split;[exact Rest|].
intro Good;apply Bool.andb_true_iff in Good as [Frame Known].
exact(bound_output_trace_transport flag _ _ s u (framed_sound _ _ Frame _ _ _ H I) Edge Origin Known).
+ exists flag;split.
* apply Bool.andb_true_iff in Rest;destruct(negb _);tauto.
* exact(bound_output_trace_transport flag _ _ s s eq_refl Edge Origin).
+ exists false;split;[exact(output_flow_body s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists false;split;[exact(output_flow_body s _ _ _ _ _ Code H)|intros X;discriminate X].
+ exists(output_after_stmt p flag);split;[exact Rest|].
intros Good;apply Bool.andb_true_iff in Good as [_ Known].
exact(bound_output_trace_transport flag _ _ s (dec_clock s) eq_refl Edge Origin Known).
+ exists(output_after_stmt p flag);split.
* change((true && output_flow (output_after_stmt p(output_after_stmt p flag)) p)%bool=true).
unfold output_after_stmt in *;destruct(framed _ _);exact Rest.
* intros Good;apply Bool.andb_true_iff in Good as [Frame Known].
exact(bound_output_trace_transport flag _ _ s u (framed_sound _ _ Frame _ _ _ H2 ltac:(destruct H3 as [->| ->];exact I)) Edge Origin Known).
+ exists false;split;[exact Rest|intros X;discriminate X].
+ exists(output_after_call key f flag);split;[exact Rest|].
intro Good;apply Bool.orb_true_iff in Good as [New|Old].
* apply Bool.andb_true_iff in New as [Key Name];apply bool_decide_spec in Key,Name;subst key f.
pose proof H as(vs & Args & Look & Fresh).
unfold lookup_code in Look;rewrite Code,output_wrapper_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as <- _ <-|discriminate].
destruct(shaped_one val ltac:(eassumption)) as (ptr & ->).
exists ptr,(set_locals ls(dec_clock s)),u,q,(set_var(strlit "out")(ValWord ptr)(set_locals(locals s)u));split.
-- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
-- split;[eapply reached_child;[exact Path|eapply bound_run;exact H]|].
split;[eassumption|split;[apply N.le_refl|]].
split.
++ match goal with Exec:evaluate(message_wrapper,_)=(Some(panSem.Return _),u) |- _=>
exact(eq_trans(evaluate_code_invariant _ _ _ _ Exec) Code)
end.
++ split;[reflexivity|split;[|split;[apply reached_root|eexists;exists args,sh;split;[exact Path|reflexivity]]]].
cbn [checked_output_tails] in TailCheck;apply Bool.andb_true_iff in TailCheck as [FreshTail _].
exact FreshTail.
* apply Bool.andb_true_iff in Old as [Key Known].
eapply(bound_output_trace_transport flag _ _ s _);[|exact Edge|exact Origin|exact Known].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=strlit "out")) as[->|];[discriminate Key|reflexivity].
Qed.
Lemma output_trace_reached:
code start=guest_table ->output_flow false root=true ->checked_output_tails root=true ->
forall p s,reached root start p s ->
exists flag,output_flow flag p=true /\output_trace flag p s.
Proof.
intros C Check T p s At;destruct(bound_output_trace_reached C Check T p s At)as(flag & Flow & Origin).
exists flag;split;[exact Flow|intros Live].
destruct(Origin Live)as(ptr & en & ret & tail & caller & Name & Entry & Run & Time & Code & Globals & Checked & Trace & _).
exists ptr,en,ret,tail,caller;auto 9.
Qed.
End Output.
End Qz7b5.

Module Qz7b6.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import extra.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters.
Import Qzb1 Qz1d5 Qzb Qz22 Qz3b0 Qz128 Qzd Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition encoded_transaction_result (base:word 64) ret:=
exists (buf:word 64) n,w2n base<=w2n buf<w2n base+10 /\1<=n<=heapEnd /\
ret=panSem.RStruct[ValWord buf;ValWord(n2w n)].
Definition transaction_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t"))) Skip.
Lemma transaction_prefix_locals {F}(s t:state 64 F) dst p:
has_word s(strlit "start")dst ->has_word s(strlit "p")p ->
evaluate(transaction_prefix,s)=(None,t) ->
has_word t(strlit "p")p /\(has_word t(strlit "start")dst \/has_word t(strlit "start")(dst-n2w 1)%w).
Proof.
intros D P E;unfold transaction_prefix in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]in E;try discriminate E;destruct(negb _)in E.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as <-;auto. }
destruct(seq_done _ _ _ _ E)as(u & A & Store);destruct(assignment_state _ _ _ _ A)as(v & Read & ->).
cbn[eval OPT_MMAP loc]in Read;rewrite D in Read;injection Read as <-.
unfold has_word;rewrite(store_byte_locals _ _ _ _ Store);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma finished_transaction_pair {F}(s t:state 64 F) base dst p ret:
has_word s(strlit "start")dst ->has_word s(strlit "p")p ->
256<=w2n base ->w2n base<=w2n dst<w2n base+10 ->
w2n base+10<=w2n p<=heapEnd+225 ->
evaluate(panLang.Return(panLang.RStruct[loc "start";Op asm.Sub[loc "p";loc "start"]]),s)=(Some(panSem.Return ret),t) ->
encoded_transaction_result base ret.
Proof.
intros D P Low Dest End Run;pose proof(returned_expression _ _ _ _ Run)as R.
cbn[eval loc OPT_MMAP]in R;rewrite !D,P in R.
change(Some(panSem.RStruct[ValWord dst;ValWord(p-dst)%w])=Some ret)in R;injection R as <-.
exists dst,(w2n(p-dst)%w);rewrite n2w_w2n;split;[exact Dest|split;[|reflexivity]].
rewrite word_sub_w2n;[lia|apply WORD_LS;lia].
Qed.
End Qz7b6.

Module Qz7b7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.

Import Qz2a8 Qz3c4 Qz3bc Qz1e Qz8b Qzb Qz8a Qz2c0 Qz12c Qz1d1 Qz3bd Qz1e2 Qz1d0 Qz1d5.
Open Scope N_scope.
Local Opaque evaluate.
Definition with_row_width:=match access_encoding_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>Skip end.
Definition key_binding:=match prefix_target (decl_name "j") [strlit "ns"] with_row_width with Some p=>p|_=>Skip end.
End Qz7b7.

Module Qz7b8.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Qzd5 Qzd Qzb Qzb2 Qz1e Qz3d8 Qz402 Qz3d1.
Open Scope N_scope.
Local Opaque evaluate.

(** Covers both address and storage-key writes in the access-list encoder. *)
Theorem access_string_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
9<=w2n len<=55 ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+w2n len)) /\w2n dst+(1+w2n len)<=heapEnd+31 /\
globals t=globals s /\unchanged_around_bytes s t (w2n dst)(1+w2n len).
Proof.
intros M D Nn Width Fit Run.
assert(Ne:len<>n2w 1) by (intros ->;change(9<=1<=55) in Width;lia).
pose proof(branch_guard s _ _ (n2w 1) Nn) as Guard;destruct(bool_decide _) eqn:Test in Guard;[apply bool_decide_spec in Test;contradiction|].
rewrite evaluate_eqn in Run;cbn [encode_bytes function_body Ast.guestFn_rlp_encode_bytes body evaluate_body] in Run;
rewrite fix_clock_evaluate,(take_false _ _ _ _ Guard),(evaluate_eqn Skip) in Run.
change(evaluate(string_long,s)=(Some(panSem.Return ret),t)) in Run.
destruct(short_string_long _ _ _ _ _ (proj1 M) D Nn (proj2 Width) ltac:(lia) Run) as (R & G & Mem).
destruct(completed_string_long _ _ _ _ _ M D Nn Fit Run) as (k & _ & End & Val & _).
unfold string_frontier in End.
assert(B:heapEnd+31<dimword 64) by (vm_compute;reflexivity).
assert(K:k<dimword 64) by lia.
rewrite R in Val;injection Val as Eq;change((1+w2n len) mod dimword 64=k mod dimword 64) in Eq.
rewrite !N.mod_small in Eq by lia.
repeat split;try assumption;lia.
Qed.
End Qz7b8.

Module Qz7b9.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz402 Qz3dd Qz3dc.
Import Qz3d9 Qz7b8.
Definition put_fixed_bytes src width:=width_call(strlit "rlp_encode_bytes")[loc "p";src;Const(n2w width)].
Lemma fixed_bytes_advance {F} (s u t:state 64 F) p src width:
mapped s ->has_word s(strlit "p")p ->9<=width<=55 ->w2n p+128<dimword 64 ->
evaluate(put_fixed_bytes src width,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
has_word t(strlit "p")(p+n2w(1+width))%w /\w2n p+(1+width)<=heapEnd+31 /\
globals t=globals s /\unchanged_around_bytes s t (w2n p)(1+width) /\
forall key,key<>strlit "p" ->key<>strlit "w" ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros M P Width Fit Call Advance;destruct(width_call_result _ _ _ _ Call) as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s src) as [source|] in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
destruct(access_string_output entry z p _ val M D Nn ltac:(rewrite Id;exact Width) Fit Run) as (R & Bound & G & Mem).
rewrite Id in R,Bound,Mem;subst val;destruct(advance_by_width _ _ _ _ _ P Advance) as (Pt & Gt & Mt).
split;[exact Pt|split;[exact Bound|split;[exact(eq_trans Gt G)|split]]].
- intros a Outside;rewrite Mt;apply Mem;exact Outside.
- intros key Kp Kw;destruct(assignment_state _ _ _ _ Advance) as (v & _ & ->).
cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _] => destruct test;try congruence end;reflexivity.
Qed.

Definition key_source:exp 64:=Op asm.Add[loc "keys";Panop Mul[loc "j";Const(n2w 32)]].
Definition next_key:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition key_row:=Seq(put_fixed_bytes key_source 32)(Seq cursor_advance next_key).
Definition key_rows:=While(Cmp asm.Lower(loc "j")(loc "ns")) key_row.

Theorem encoded_keys {F} (s t:state 64 F) j ns p:
mapped s ->has_word s(strlit "j")j ->has_word s(strlit "ns")ns ->
has_word s(strlit "p")p ->w2n j<=w2n ns ->w2n p<=heapEnd+100 ->
evaluate(key_rows,s)=(None,t) ->
let bytes:=33*(w2n ns-w2n j) in
has_word t(strlit "p")(p+n2w bytes)%w /\w2n p+bytes<=N.max(w2n p)(heapEnd+31) /\
globals t=globals s /\unchanged_around_bytes s t (w2n p) bytes.
Proof.
remember(clock s) as fuel;revert s Heqfuel t j ns p.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t j ns p M J Ns P Le Fit E.
rewrite evaluate_eqn in E;cbn [key_rows evaluate_body eval loc] in E;rewrite J,Ns in E;cbn [ValWord asm.word_cmp] in E;rewrite word_lo_w2n in E.
destruct(w2n j <? w2n ns) eqn:Test.
2:{ apply N.ltb_ge in Test;assert(Eq:w2n ns-w2n j=0) by lia;rewrite Eq;cbn;injection E as <-;rewrite(proj1 WORD_ADD_0);repeat split;try assumption;try lia;intros;reflexivity. }
apply N.ltb_lt in Test;cbn in E;destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(key_row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound key_row eq_refl _ _ _ Body) as Ordinary;destruct r;contradiction || discriminate E. }
destruct(seq_done _ _ _ _ Body) as (a & Call & Tail);destruct(seq_done _ _ _ _ Tail) as (b & Advance & Next).
assert(Room:heapEnd+256<dimword 64) by (vm_compute;reflexivity).
destruct(fixed_bytes_advance (dec_clock s) a b p key_source 32 M P ltac:(lia) ltac:(lia) Call Advance)
as (Pb & Bound & Gb & Outside & Keep).
assert(Jb:has_word b(strlit "j")j) by (unfold has_word;rewrite Keep by discriminate;exact J).
assert(Nb:has_word b(strlit "ns")ns) by (unfold has_word;rewrite Keep by discriminate;exact Ns).
destruct(assignment_state _ _ _ _ Next) as (v & Inc & U).
rewrite(increment_eval _ _ _ _ Jb) in Inc;injection Inc as <-.
assert(Ju:has_word u(strlit "j")(j+n2w 1)%w) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:has_word u(strlit "ns")ns) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Pu:has_word u(strlit "p")(p+n2w 33)%w) by (rewrite U;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pb).
assert(Jstep:w2n(j+n2w 1)%w=w2n j+1) by (apply frame_slot_offset;pose proof(w2n_lt ns);lia).
assert(Pstep:w2n(p+n2w 33)%w=w2n p+33) by (apply frame_slot_offset;lia).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t _ ns _ (mapped_preserved _ _ _ _ Body M) Ju Nu Pu
ltac:(rewrite Jstep;lia) ltac:(rewrite Pstep;lia) E) as (Ptr & End & G & Mem).
rewrite Jstep in Ptr,End,Mem;rewrite Pstep in End,Mem.
assert(Sum:33*(w2n ns-w2n j)=33+33*(w2n ns-(w2n j+1))) by lia.
cbn zeta;split;[rewrite Sum,<-word_add_n2w,WORD_ADD_ASSOC;exact Ptr|split;[lia|split]].
- rewrite G,U;exact Gb.
- intros addr Disjoint;rewrite Mem by (destruct Disjoint;[left|right];lia);rewrite U;apply Outside;destruct Disjoint;[left|right];lia.
Qed.

Import Qz1f Qz182 Qz2a8.
End Qz7b9.

Module Qz7ba.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma written_header_length {F} (s t:state 64 F) result:
evaluate(function_body guestFn_rlp_write_header,s)=(Some(panSem.Return result),t) ->
exists n,has_word s(strlit "n")n.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [function_body guestFn_rlp_write_header body evaluate_body] in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
unfold has_word;destruct(FLOOKUP(locals s)(strlit "n")) as [[[n]| |]|];try discriminate E;exists n;reflexivity.
Qed.
Lemma returning_list_header {F} (s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "dst")dst ->w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D in Tail.
destruct(FLOOKUP(locals s)(strlit "payload_len")) as [v|] in Tail;[|discriminate Tail];cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
destruct(written_header_length entry z ret Run) as (n & Nn).
apply(rlp_header_output_range entry z dst n ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition put_list_header e:=width_call(strlit "rlp_encode_list_header")[loc "p";e].
Lemma list_header_advance {F} (s u t:state 64 F) p e:
mapped s ->has_word s(strlit "p")p ->w2n p+9<=dimword 64 ->
evaluate(put_list_header e,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\has_word t(strlit "p")(p+n2w k)%w /\globals t=globals s /\unchanged_around_bytes s t (w2n p) k.
Proof.
intros M P Fit Call Advance;destruct(width_call_result _ _ _ _ Call) as
(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s e) as [n|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header entry z p val (proj1 M) D Fit Run) as (k & Bound & -> & G & Mem).
destruct(advance_by_width _ _ _ _ _ P Advance) as (Ptr & Gt & Mt).
exists k;split;[exact Bound|split;[exact Ptr|split;[exact(eq_trans Gt G)|intros a H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qz7ba.

Module Qz7bb.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz7b7 Qz7b9 Qz8e Qz96 Qz22 Qz8a Qzb1.
Definition cursor_post {F} (s t:state 64 F) (p:word 64) cap:=
exists q,has_word t(strlit "p")q /\ w2n p<=w2n q<=cap /\ globals t=globals s /\
(forall a,w2n a+8<=w2n p ->memory t a=memory s a).
Lemma key_binding_post {F} (s t:state 64 F) p ns:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "ns")ns ->w2n p<=heapEnd+40 ->
evaluate(key_binding,s)=(None,t) ->cursor_post s t p (heapEnd+40).
Proof.
intros M P Ns Fit E;destruct(normal_decl _ _ _ _ _ _ E) as (zero & end_ & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))s) in *.
assert(J:has_word entry(strlit "j")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nn:has_word entry(strlit "ns")ns) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns).
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
destruct(seq_done _ _ _ _ Tail) as (u & Loop & Inc).
destruct(encoded_keys entry u _ ns p M J Nn Pe ltac:(change(0<=w2n ns);lia) ltac:(lia) Loop)
as (Q & Bound & G & Outside).
set(bytes:=33*(w2n ns-w2n(n2w 0:word 64))) in *.
assert(Room:heapEnd+100<dimword 64) by (vm_compute;reflexivity).
destruct(assignment_state _ _ _ _ Inc) as (v & _ & ->).
exists(p+n2w bytes)%w;split.
- apply leave_word;[discriminate|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q].
- rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros a Low;apply Outside;left;exact Low]].
Qed.

Import Qz7ba Qz3d6 Qza1.
Definition row_path {F} cmd cap cap':=forall (s t:state 64 F) p ns,
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "ns")ns ->w2n p<=cap ->
evaluate(cmd,s)=(None,t) ->cursor_post s t p cap'.
Lemma row_decl {F} key shape e cmd a b:key<>strlit "p" ->key<>strlit "ns" ->
@row_path F cmd a b ->@row_path F (Dec key shape e cmd) a b.
Proof.
intros Kp Kn H s t p ns M P Ns Cap E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
set(entry:=set_var key v s) in *.
assert(Keep:forall name,name<>key ->FLOOKUP(locals entry)name=FLOOKUP(locals s)name).
{ intros name Ne;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(H entry u p ns M ltac:(unfold has_word;rewrite Keep by congruence;exact P)
ltac:(unfold has_word;rewrite Keep by congruence;exact Ns) Cap Run) as (q & Q & Range & G & Mem).
exists q;split;[apply leave_word;assumption|auto].
Qed.
Lemma row_header_measure {F} arg cmd a b:@row_path F cmd a b ->
@row_path F (DecCall(strlit "ih")One(strlit "rlp_list_header_len")[arg]cmd) a b.
Proof.
intros H s t p ns M P Ns Cap E;destruct(normal_bind _ _ _ _ _ _ _ E) as
(vs & body & ls & rt & val & z & u & _ & L & Measure & Run & ->).
rewrite(proj1 M) in L.
pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl
_ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Measure) as Data.
set(entry:=set_var(strlit "ih")val(set_locals(locals s)z)) in *.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Measure M).
destruct(H entry u p ns Me ltac:(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P)
ltac:(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ns) Cap Run) as (q & Q & Range & G & Mem).
exists q;split;[apply leave_word;[discriminate|exact Q]|split;[exact Range|split]].
- exact(eq_trans G (f_equal snd Data)).
- intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data)).
Qed.

Definition cursor_pair {F} call cap cap':=forall (s u t:state 64 F) p,mapped s ->
has_word s(strlit "p")p ->w2n p<=cap ->evaluate(call,s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->cursor_post s t p cap'.
Lemma row_pair {F} call tail a b c:framed(strlit "ns")call=true ->
@cursor_pair F call a b ->@row_path F tail b c ->
@row_path F (Seq call(Seq cursor_advance tail)) a c.
Proof.
intros Safe Head Tail s t p ns M P Ns Cap E;destruct(seq_done _ _ _ _ E) as (u & Call & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & Advance & End).
destruct(Head _ _ _ _ M P Cap Call Advance) as (q & Q & Range & G & Mem).
assert(Nz:has_word z(strlit "ns")ns) by
(unfold has_word;rewrite(framed_sound (strlit "ns") cursor_advance eq_refl _ _ _ Advance Logic.I),(framed_sound _ _ Safe _ _ _ Call Logic.I);exact Ns).
pose proof(mapped_preserved _ _ _ _ Advance (mapped_preserved _ _ _ _ Call M)) as Mz.
destruct(Tail _ _ _ _ Mz Q Nz (proj2 Range) End) as (r & R & Bound & G' & Mem').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;rewrite Mem' by lia;apply Mem;exact Low]]].
Qed.
Lemma row_header {F} e cap:cap+9<dimword 64 ->@cursor_pair F (put_list_header e) cap (cap+9).
Proof.
intros Fit s u t p M P Cap E A;destruct(list_header_advance _ _ _ _ _ M P ltac:(lia) E A) as (k & B & Q & G & Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.
Lemma row_address {F} src cap:cap+128<dimword 64 ->@cursor_pair F (put_fixed_bytes src 20) cap (heapEnd+31).
Proof.
intros Fit s u t p M P Cap E A;destruct(fixed_bytes_advance _ _ _ _ _ 20 M P ltac:(lia) ltac:(lia) E A) as (Q & B & G & Mem & _).
exists(p+n2w 21)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr Low;apply Mem;left;exact Low]]].
Qed.

Lemma row_after_width {F}:@row_path F with_row_width (heapEnd+40)(heapEnd+40).
Proof.
apply row_decl;[discriminate|discriminate|apply row_header_measure].
eapply(row_pair (put_list_header _) _);[reflexivity|apply row_header;vm_compute;reflexivity|].
eapply(row_pair (put_fixed_bytes _ 20) _);[reflexivity|apply row_address;vm_compute;reflexivity|].
eapply(row_pair (put_list_header _) _);[reflexivity|apply row_header;vm_compute;reflexivity|].
apply row_decl;[discriminate|discriminate|].
exact(@key_binding_post F).
Qed.
Import Qz2a8 Qz2c0.
Theorem access_row_output {F} (s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(access_encoding_body,s)=(None,t) ->cursor_post s t p (heapEnd+40).
Proof.
intros M P Fit E;destruct(normal_decl _ _ _ _ _ _ E) as (rec & u & _ & R & ->).
destruct(normal_decl _ _ _ _ _ _ R) as (val & z & A & Body & ->).
destruct(scalar_load_word _ _ _ A) as (ns & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:has_word entry(strlit "ns")ns) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(row_after_width entry z p ns M Pe Ns Fit Body) as (q & Q & Bound & G & Mem).
exists q;split;[apply leave_word;[discriminate|apply leave_word;[discriminate|exact Q]]|auto].
Qed.
End Qz7bb.

Module Qz7bc.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz7b7 Qz7b9 Qz8e Qz96 Qz22 Qz8a Qzb1.
Import Qz7bb Qz3c4 Qz3bc Qz3ca Qz2a8 Qz76 Qz1d0 Qz1e3 Qz6f Qzeb.
Import Qz1b2 Qz171 Qzbf.
Fixpoint closed_break (p:prog 64):bool:=
match p with Dec _ _ _ b|DecCall _ _ _ _ b=>closed_break b
|Seq a b=>closed_break a && closed_break b|While _ _=>true|_=>falls_through p end.
Lemma closed_break_sound {F} p:closed_break p=true ->forall s t:state 64 F,evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros H st final E;try solve [exact(falls_through_sound _ H _ _ _ E)|exact(no_loop_break _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(IHp H _ _ B).
- apply Bool.andb_true_iff in H as (A & B);destruct(evaluate(p1,st)) as [[r|] u] eqn:R;[injection E as -> _;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[r|] u];[destruct r|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:B;injection E as -> _;exact(IHp H _ _ B).
Qed.
Definition access_rows:=While(Cmp asm.Lower(loc "i")(loc "n"))access_encoding_body.
End Qz7bc.

Module Qz7bd.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz7b7 Qz7b9 Qz8e Qz96 Qz22 Qz8a Qzb1.
Import Qz7bb Qz3c4 Qz3bc Qz3ca Qz2a8 Qz76 Qz1d0 Qz1e3 Qz6f Qzeb.
Import Qz7bc Qzc Qz75.
Lemma access_rows_cursor {F} (s t:state 64 F) p:
mapped s ->has_word s(strlit "p")p ->w2n p<=heapEnd+40 ->
evaluate(access_rows,s)=(None,t) ->cursor_post s t p (heapEnd+40).
Proof.
remember(clock s) as fuel;revert s Heqfuel t p;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t p M P Fit E;rewrite evaluate_eqn in E;cbn [access_rows evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|] eqn:Guard;try discriminate E;destruct(negb _) eqn:Go.
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
apply Bool.negb_true_iff in Go;assert(NZ:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ Guard NZ) as (i & n & I & _).
pose proof(access_encoder_stride (dec_clock s) i I) as Inc.
destruct(evaluate(access_encoding_body,dec_clock s)) as [[r|] u] eqn:Body;rewrite ?Body in Inc.
{ destruct r;try discriminate E;try contradiction;exfalso;exact(closed_break_sound access_encoding_body eq_refl _ _ Body). }
destruct(access_row_output (dec_clock s) u p M P Fit Body) as (q & Q & Bound & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t q (mapped_preserved _ _ _ _ Body M) Q (proj2 Bound) E)
as (out & Out & Range & G' & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans G' G)|intros a Low;rewrite Keep by lia;apply Mem;exact Low]]].
Qed.

Import Qz7ba Qz3d6 Qza1 Qzb0 Qz99 Qzc7 Qz137.
Definition access_writer:=function_body guestFn_tx_put_access_list.
Theorem access_list_output {F} (s t:state 64 F) dst ret:
mapped s ->has_word s(strlit "dst")dst ->w2n dst<=heapEnd+31 ->
evaluate(access_writer,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=heapEnd+40 /\ret=ValWord(n2w bytes) /\
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M D Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pl & z & end_ & _ & L & Meas & Run & ->).
rewrite(proj1 M) in L.
pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "access_list_payload_len") eq_refl
_ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Meas) as Data.
lazymatch type of Run with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Ms:mapped start) by exact(mapped_preserved _ _ _ _ Meas M).
assert(Dstart:has_word start(strlit "dst")dst) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (args & header & hs & sh & h & mid & fin & A & Lh & Header & Next & ->).
cbn [OPT_MMAP eval] in A;rewrite Dstart in A;destruct(FLOOKUP(locals start)(strlit "pl")) as [val|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 Ms),Fn in Lh;destruct(_ && _)%bool in Lh;[injection Lh as <- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(De:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:heapEnd+100<dimword 64) by (vm_compute;reflexivity).
destruct(returning_list_header entry mid dst h (proj1 Ms) De ltac:(lia) Header) as (width & Small & -> & Gh & Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (p & endp & Add & R & ->).
cbn [eval OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;rewrite Dstart in Add;injection Add as <-.
rewrite(proj1 WORD_ADD_0) in R.
destruct(returned_decl _ _ _ _ _ _ _ R) as (zero & last & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(P:has_word first(strlit "p")(dst+n2w width)%w) by
(unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:has_word first(strlit "dst")dst) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Dstart).
assert(Mf:mapped first) by exact(mapped_preserved _ entry _ _ Header Ms).
assert(Start:w2n(dst+n2w width)%w=w2n dst+width) by (apply frame_slot_offset;lia).
destruct(seq_return_after access_rows _ first last ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) access_rows eq_refl) Tail)
as (u & Loop & End).
destruct(access_rows_cursor first u _ Mf P ltac:(rewrite Start;lia) Loop) as (q & Q & Bound & G & Keep).
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word;rewrite(framed_sound (strlit "dst") access_rows eq_refl _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w)) by (cbn [eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(encoding_return _ _ _ _ _ Sub End) as (-> & ->).
rewrite Start in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite <-(word_sub_w2n q dst) by (apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G (eq_trans Gh (f_equal snd Data)))|intros addr Low].
change(memory u addr=memory s addr);rewrite Keep by (rewrite Start;lia).
exact(eq_trans(Hmem addr (or_introl Low))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qz7bd.

Module Qz7be.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz402 Qz3dd Qz3dc.
Definition put_calldata:=width_call(strlit "rlp_encode_bytes")[loc "p";tx_field 192;tx_field 200].
Import Qz3d9 Qz2c0.
Definition after_calldata:=match before_calldata with Seq _ (Seq _ q)=>q|_=>Skip end.
End Qz7be.

Module Qz7bf.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz2c1 Qz171 Qz22.
Definition field_cursor {F} cmd cap cap':=forall (s t:state 64 F) p,mapped s ->
has_word s(strlit "p")p ->w2n p<=cap ->evaluate(cmd,s)=(None,t) ->cursor_post s t p cap'.
Lemma optional_cursor {F} guard cmd cap cap':cap<=cap' ->@field_cursor F cmd cap cap' ->
@field_cursor F (If guard cmd Skip) cap cap'.
Proof.
intros Fits Step s t p M P Fit E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s guard) as [[[w]| |]|];try discriminate E;destruct(negb _);[exact(Step _ _ _ M P Fit E)|].
rewrite evaluate_eqn in E;injection E as <-;exists p;repeat split;try assumption;try lia;auto.
Qed.


Definition access_call:=width_call(strlit "tx_put_access_list")[loc "p";tx_field 208;tx_field 216].
Definition access_field:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))(Seq access_call cursor_advance) Skip.
Definition after_access_field:=match after_calldata with Seq _ rest=>rest|_=>Skip end.
Lemma access_call_cursor {F}:@field_cursor F (Seq access_call cursor_advance)(heapEnd+31)(heapEnd+40).
Proof.
intros s t p M P Fit E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
destruct(width_call_result _ _ _ _ Call) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(tx_field 208)) as [r|] in Args;[|discriminate Args];destruct(eval s(tx_field 216)) as [n|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "tx_put_access_list")=Some([(strlit "dst",One);(strlit "recs",One);(strlit "n",One)],(access_writer,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_list_output entry z p val M D Fit Run) as (k & Lo & Hi & -> & G & Mem).
destruct(advance_by_width _ _ _ _ k P Advance) as (Q & Gt & Mt).
assert(Room:heapEnd+40<dimword 64) by (vm_compute;reflexivity).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;apply Mem;exact H]]].
Qed.
End Qz7bf.

Module Qz7c0.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz7b7 Qz7b9 Qz8e Qz96 Qz22 Qz8a Qzb1.
Import Qz7bb Qz3c4 Qz3bc Qz3ca Qz2a8 Qz76 Qz1d0 Qz1e3 Qz6f Qzeb.
Import Qz7bc Qzc Qz75.
Import Qz7bf Qz171 Qz99 Qzb0 Qzc7 Qz137.
Definition blob_writer:=function_body guestFn_tx_put_blob_hashes.
Definition blob_source:exp 64:=Op asm.Add[loc "buf";Panop Mul[loc "i";Const(n2w 32)]].
Definition increment_i:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition blob_row:=Seq(put_fixed_bytes blob_source 32)(Seq cursor_advance increment_i).
Definition blob_rows:=While(Cmp asm.Lower(loc "i")(loc "n"))blob_row.
Lemma blob_row_cursor {F} cap:heapEnd+31<=cap ->cap+128<dimword 64 ->@field_cursor F blob_row cap cap.
Proof.
intros Lo Fit s t p M P Cap E;destruct(seq_done _ _ _ _ E) as (u & A & More).
destruct(seq_done _ _ _ _ More) as (z & Adv & Inc).
destruct(fixed_bytes_advance _ _ _ _ _ 32 M P ltac:(lia) ltac:(lia) A Adv) as (Q & Bound & G & Mem & _).
destruct(assignment_state _ _ _ _ Inc) as (v & _ & ->).
exists(p+n2w 33)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Q|].
rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]].
Qed.
Lemma cursor_while {F} g row cap:falls_through row=true ->@field_cursor F row cap cap ->@field_cursor F (While g row) cap cap.
Proof.
intros Falls Head s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t p M P Fit E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound row Falls _ _ _ Body) as Ord;destruct r;discriminate E || contradiction. }
destruct(Head (dec_clock s) u p M P Fit Body) as (q & Q & Range & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t q (mapped_preserved _ _ _ _ Body M) Q (proj2 Range) E)
as (out & Out & Bound & Gu & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;rewrite Keep by lia;apply Mem;exact H]]].
Qed.

Import Qz7ba Qz9b Qz1ee.
Definition stream_body (size:exp 64) rows:prog 64:=
DecCall(strlit "w") One (strlit "rlp_encode_list_header")[loc "dst";size]
(Dec(strlit "p") One (Op asm.Add[loc "dst";loc "w"])
(Dec(strlit "i") One (Const(n2w 0))(Seq rows(panLang.Return(Op asm.Sub[loc "p";loc "dst"]))))).
Definition anchored_post {F} (s t:state 64 F) (base p:word 64) cap:=
exists q,has_word t(strlit "p")q /\w2n p<=w2n q<=cap /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Definition anchored_cursor {F} rows cap cap':=forall (s t:state 64 F) base top p,mapped s ->
has_word s(strlit "p")p ->w2n base<=w2n p<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n heap_limit ->
evaluate(rows,s)=(None,t) ->anchored_post s t base p cap'.
Lemma anchor_field_cursor {F} rows a b:@field_cursor F rows a b ->@anchored_cursor F rows a b.
Proof.
intros Cmd s t base top p M P Fit Hp Range E;destruct(Cmd s t p M P (proj2 Fit) E) as (q & Q & Pos & G & Keep).
exists q;split;[exact Q|split;[exact Pos|split;[exact G|intros addr Low;apply Keep;lia]]].
Qed.
Theorem stream_body_output {F} size rows cap cap' (s t:state 64 F) (base top dst:word 64) ret:
framed(strlit "dst")rows=true ->all_returns(fun _=>false)rows=true ->
@anchored_cursor F rows cap cap' ->cap<dimword 64 ->
mapped s ->has_word s(strlit "dst")dst ->w2n base<=w2n dst ->w2n dst+9<=cap ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n heap_limit ->
evaluate(stream_body size rows,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=cap' /\ret=ValWord(n2w bytes) /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros Fr NoReturn Cursor Room M D Low Fit Hp Limits Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (args & header & hs & sh & h & mid & fin & A & Lh & Header & Next & ->).
cbn [OPT_MMAP] in A;change(eval s(loc "dst")=Some(ValWord dst)) in D;rewrite D in A;destruct(eval s size) as [v|] in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lh;rewrite(proj1 M),Fn in Lh;destruct(_ && _)%bool in Lh;[injection Lh as <- <- <-|discriminate Lh].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(De:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(returning_list_header entry mid dst h (proj1 M) De ltac:(lia) Header) as (width & Small & -> & Gh & Hmem).
destruct(returned_decl _ _ _ _ _ _ _ Next) as (p & endp & Add & R & ->).
cbn [loc eval OPT_MMAP set_var set_locals locals] in Add;rewrite !FLOOKUP_UPDATE in Add;change(has_word s(strlit "dst")dst) in D;rewrite D in Add;injection Add as <-.
rewrite(proj1 WORD_ADD_0) in R.
destruct(returned_decl _ _ _ _ _ _ _ R) as (zero & last & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(P:has_word first(strlit "p")(dst+n2w width)%w) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Df:has_word first(strlit "dst")dst) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D).
assert(Mf:mapped first) by exact(mapped_preserved _ entry _ _ Header M).
assert(Pos:w2n(dst+n2w width)%w=w2n dst+width) by (apply frame_slot_offset;lia).
destruct(seq_return_after rows _ first last ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) rows NoReturn) Tail) as (u & Loop & End).
assert(Hf:FLOOKUP(globals first)(strlit "heap_ptr")=Some(ValWord top)) by (change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord top));rewrite Gh;exact Hp).
destruct(Cursor first u base top _ Mf P ltac:(rewrite Pos;lia) Hf Limits Loop) as (q & Q & Bound & G & Keep).
assert(Du:has_word u(strlit "dst")dst) by (unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ Loop Logic.I);exact Df).
assert(Sub:eval u(Op asm.Sub[loc "p";loc "dst"])=Some(ValWord(q-dst)%w)) by (cbn [eval loc OPT_MMAP];rewrite Q,Du;reflexivity).
destruct(encoding_return _ _ _ _ _ Sub End) as (-> & ->).
rewrite Pos in Bound;exists(w2n q-w2n dst);split;[lia|split;[lia|split]].
- rewrite <-(word_sub_w2n q dst) by (apply WORD_LS;lia);rewrite n2w_w2n;reflexivity.
- split;[exact(eq_trans G Gh)|intros addr H;change(memory u addr=memory s addr);rewrite Keep by exact H;apply Hmem;left;lia].
Qed.

Definition list_output {F} func a b:=forall (s t:state 64 F) (base top dst:word 64) ret,mapped s ->
has_word s(strlit "dst")dst ->w2n base<=w2n dst<=a ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->w2n base<=w2n top<=w2n heap_limit ->
evaluate(func,s)=(Some(panSem.Return ret),t) ->
exists bytes,1<=bytes /\w2n dst+bytes<=b /\ret=ValWord(n2w bytes) /\globals t=globals s /\
forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Theorem blob_list_output {F}:@list_output F blob_writer (heapEnd+73)(heapEnd+82).
Proof.
intros s t base top dst ret M D B Hp Range E.
eapply(stream_body_output (Panop Mul[Const(n2w 33);loc "n"]) blob_rows (heapEnd+82) (heapEnd+82) s t base top dst ret);
[reflexivity|reflexivity|apply anchor_field_cursor,cursor_while;[reflexivity|apply blob_row_cursor;vm_compute;discriminate || reflexivity]|
vm_compute;reflexivity|exact M|exact D|lia|lia|exact Hp|exact Range|exact E].
Qed.
End Qz7c0.

Module Qz7c1.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz2c1 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Lemma anchored_pair_then {F} call tail a b c:
@anchored_cursor F (Seq call cursor_advance) a b ->@anchored_cursor F tail b c ->
@anchored_cursor F (Seq call(Seq cursor_advance tail)) a c.
Proof.
intros H T s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & Call & Rest).
destruct(seq_done _ _ _ _ Rest) as (z & A & End).
assert(Pair:evaluate(Seq call cursor_advance,s)=(None,z)) by (rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact A).
destruct(H s z base top p M P Pos Hp Range Pair) as (q & Q & B & G & Keep).
destruct(T z t base top q (mapped_preserved _ _ _ _ Pair M) Q ltac:(lia) ltac:(rewrite G;exact Hp) Range End) as (r & R & B' & G' & Keep').
exists r;split;[exact R|split;[lia|split;[congruence|intros addr Low;exact(eq_trans(Keep' addr Low)(Keep addr Low))]]].
Qed.
Lemma anchored_scalar {F} e a:a+56<dimword 64 ->@anchored_cursor F (Seq(put_scalar e)cursor_advance) a (a+33).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & Call & Step).
destruct(scalar_field_effect s u t base p top e (proj1 M) P Hp Range (proj1 Pos) ltac:(lia) Call Step)
as (n & Small & Q & G & Keep).
exists(p+n2w n)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|auto]].
Qed.
Definition list_call f x y:=width_call f [loc "p";x;y].
Lemma anchored_list_call {F} f x y arg1 arg2 func a b:
FLOOKUP guest_table f=Some([(strlit "dst",One);(arg1,One);(arg2,One)],(func,One)) ->
arg1<>strlit "dst" ->arg2<>strlit "dst" -> b<dimword 64 ->@list_output F func a b ->
@anchored_cursor F (Seq(list_call f x y)cursor_advance) a b.
Proof.
intros Fn K1 K2 Room Output s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
destruct(width_call_result _ _ _ _ Call) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s x) as [v|] in Args;[|discriminate Args];destruct(eval s y) as [w|] in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;
cbn;repeat match goal with |- context[if ?z then _ else _]=>destruct z;try congruence end;reflexivity. }
destruct(Output entry z base top p val M D Pos Hp Range Run) as (k & Lo & Hi & -> & G & Mem).
destruct(advance_by_width _ _ _ _ k P Advance) as (Q & Gt & Mt).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans Gt G)|intros addr H;rewrite Mt;exact(Mem addr H)]]].
Qed.
Lemma anchored_optional {F} guard cmd a b:a<=b ->@anchored_cursor F cmd a b ->
@anchored_cursor F (If guard cmd Skip) a b.
Proof.
intros Fit H s t base top p M P Pos Hp Range E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s guard) as [[[w]| |]|];try discriminate E;destruct(negb _);[exact(H s t base top p M P Pos Hp Range E)|].
rewrite evaluate_eqn in E;injection E as <-;exists p;repeat split;try assumption;try lia;auto.
Qed.
Import Qzc7 Qz13b.




Definition blob_field:=match after_access_field with Seq f _=>f|_=>Skip end.
Definition after_blob_field:=match after_access_field with Seq _ rest=>rest|_=>Skip end.
End Qz7c1.

Module Qz7c2.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz2c1 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz3d6 Qza1 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Definition auth_writer:=function_body guestFn_tx_put_authorizations.
Definition auth_row:=snd(product_outer guestFn_tx_put_authorizations).
Definition auth_rows:=While(Cmp asm.Lower(loc "i")(loc "n"))auth_row.

Lemma anchored_word {F} e a:a+9<dimword 64 ->@anchored_cursor F (emit_word e) a (a+9).
Proof.
intros Room;apply anchor_field_cursor;intros s t p M P Fit E.
destruct(word_emission_range _ _ _ _ (proj1 M) P ltac:(lia) E) as (k & B & Q & G & Mem).
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact G|intros addr H;apply Mem;left;exact H]]].
Qed.
Lemma anchored_cursor_pair {F} call a b:@cursor_pair F call a b ->@anchored_cursor F (Seq call cursor_advance) a b.
Proof. intros Pair;apply anchor_field_cursor;intros s t p M P Fit E;destruct(seq_done _ _ _ _ E) as (u & A & B);exact(Pair s u t p M P Fit A B). Qed.
Lemma anchored_decl {F} name sh e cmd a b:name<>strlit "p" ->@anchored_cursor F cmd a b ->@anchored_cursor F (Dec name sh e cmd) a b.
Proof.
intros K Cmd s t base top p M P Pos Hp Range E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Body & ->).
set(entry:=set_var name v s) in *.
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
destruct(Cmd entry u base top p M Pe Pos Hp Range Body) as (q & Q & B & G & Keep).
exists q;split;[apply leave_word;assumption|auto].
Qed.
Lemma anchored_measure {F} name sh f es cmd a b:name<>strlit "p" ->reader_env sizing_readers f=true ->
@anchored_cursor F cmd a b ->@anchored_cursor F (DecCall name sh f es cmd) a b.
Proof.
intros K Read H s t base top p M P Pos Hp Range E;destruct(normal_bind _ _ _ _ _ _ _ E) as
(vs & body & ls & rt & val & z & u & _ & L & Measure & Run & ->).
rewrite(proj1 M) in L;pose proof(checked_readers_sound sizing_readers sizing_readers_checked f Read _ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Measure) as Data.
set(entry:=set_var name val(set_locals(locals s)z)) in *.
assert(Pe:has_word entry(strlit "p")p) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P).
assert(Gz:globals z=globals s) by exact(f_equal snd Data).
destruct(H entry u base top p (mapped_preserved _ _ _ _ Measure M) Pe Pos ltac:(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp) Range Run)
as (q & Q & B & G & Mem).
exists q;split;[apply leave_word;assumption|split;[exact B|split;[exact(eq_trans G Gz)|intros addr Low;exact(eq_trans(Mem addr Low)(f_equal(fun mg=>fst mg addr)Data))]]].
Qed.
Lemma local_cursor {F} name e cap:name<>strlit "p" ->@anchored_cursor F (Assign Local name e) cap cap.
Proof.
intros K s t base top p M P Fit Hp Range E;destruct(assignment_state _ _ _ _ E) as (v & _ & ->).
exists p;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P|];repeat split;try lia;auto.
Qed.
Lemma auth_row_cursor {F}:@anchored_cursor F auth_row (heapEnd+115)(heapEnd+115).
Proof.
apply anchored_decl;[discriminate|apply anchored_measure;[discriminate|reflexivity|]].
eapply(anchored_pair_then (put_list_header _) _);[apply anchored_cursor_pair,row_header;vm_compute;reflexivity|].
eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|].
eapply(anchored_pair_then (put_fixed_bytes _ 20) _);[apply anchored_cursor_pair,row_address;vm_compute;reflexivity|].
do 2 (eapply(anchored_pair_then (width_call(strlit "rlp_encode_word")_) _);[apply anchored_word;vm_compute;reflexivity|]).
do 2 (eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|]).
apply local_cursor;discriminate.
Qed.

Lemma anchored_while {F} g row cap:falls_through row=true ->@anchored_cursor F row cap cap ->@anchored_cursor F (While g row) cap cap.
Proof.
intros Falls Head s;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0);intros s -> t base top p M P Pos Hp Range E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ injection E as <-;exists p;repeat split;try assumption;try lia;auto. }
destruct(clock s=?0) eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(row,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(falls_through_sound row Falls _ _ _ Body) as Ord;destruct r;discriminate E || contradiction. }
destruct(Head (dec_clock s) u base top p M P Pos Hp Range Body) as (q & Q & B & G & Mem).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock u<=clock s-1) in Fuel.
destruct(IH (clock u) ltac:(lia) u eq_refl t base top q (mapped_preserved _ _ _ _ Body M) Q ltac:(lia)
ltac:(rewrite G;exact Hp) Range E) as (out & Out & Bound & Gu & Keep).
exists out;split;[exact Out|split;[lia|split;[exact(eq_trans Gu G)|intros addr H;exact(eq_trans(Keep addr H)(Mem addr H))]]].
Qed.
Theorem auth_list_output {F}:@list_output F auth_writer (heapEnd+82)(heapEnd+115).
Proof.
intros s t base top dst ret M D Pos Hp Range Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & body & ls & sh & v & z & u & _ & L & Measure & Rest & ->).
rewrite(proj1 M) in L;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "auth_list_payload_len") eq_refl
_ _ _ _ L (set_locals ls(dec_clock s)) z _ (proj1 M) Measure) as Data.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(De:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Gz:globals z=globals s) by exact(f_equal snd Data).
assert(He:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord top)) by (change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord top));rewrite Gz;exact Hp).
destruct(stream_body_output (loc "total") auth_rows (heapEnd+115)(heapEnd+115) entry u base top dst ret
eq_refl eq_refl (anchored_while _ auth_row _ eq_refl (@auth_row_cursor F)) ltac:(vm_compute;reflexivity)
(mapped_preserved _ _ _ _ Measure M) De (proj1 Pos) ltac:(lia) He Range Rest) as (k & Small & Bound & R & G & Keep).
exists k;split;[exact Small|split;[exact Bound|split;[exact R|split;[exact(eq_trans G Gz)|intros addr H;exact(eq_trans(Keep addr H)(f_equal(fun mg=>fst mg addr)Data))]]]].
Qed.
Definition auth_field:=match after_blob_field with Seq field _=>field|_=>Skip end.
Definition after_auth_field:=match after_blob_field with Seq _ tail=>tail|_=>Skip end.
End Qz7c2.

Module Qz7c3.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz2c1 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz3d6 Qza1 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Definition signature_field:=match after_auth_field with Seq p _=>p|_=>Skip end.
Definition after_signature:=match after_auth_field with Seq _ p=>p|_=>Skip end.
Definition chain_id_field:=match after_signature with Seq p _=>p|_=>Skip end.
Definition finish_encoding:=match after_signature with Seq _ p=>p|_=>Skip end.
Lemma signature_cursor {F}:@anchored_cursor F signature_field (heapEnd+115)(heapEnd+214).
Proof.
apply anchored_optional;[lia|].
do 2 (eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|]).
apply anchored_scalar;vm_compute;reflexivity.
Qed.
Definition empty_pair:prog 64:=Seq(StoreByte(loc "p")(Const(n2w 128)))
(Seq(StoreByte(increment(strlit "p")(n2w 1))(Const(n2w 128)))(Assign Local(strlit "p")(increment(strlit "p")(n2w 2)))).
Lemma chain_empty_bytes {F} a:a+2<dimword 64 ->@anchored_cursor F empty_pair a (a+2).
Proof.
intros Room s t base top p M P Pos Hp Range E;destruct(seq_done _ _ _ _ E) as (u & A & Tail);destruct(seq_done _ _ _ _ Tail) as (z & B & Adv).
destruct(byte_write_range (loc "p") _ s u p (w2n p) 1 P ltac:(lia) A) as (Lu & Gu & Mu).
assert(Pu:has_word u(strlit "p")p) by (unfold has_word;rewrite Lu;exact P).
pose proof(increment_eval u _ _ (n2w 1) Pu) as Ad.
assert(One:w2n(p+n2w 1)%w=w2n p+1) by (apply frame_slot_offset;lia).
destruct(byte_write_range _ _ u z _ (w2n p+1) 1 Ad ltac:(rewrite One;lia) B) as (Lz & Gz & Mz).
assert(Pz:has_word z(strlit "p")p) by (unfold has_word;rewrite Lz;exact Pu).
destruct(assignment_state _ _ _ _ Adv) as (v & V & ->);rewrite(increment_eval _ _ _ _ Pz) in V;injection V as <-.
exists(p+n2w 2)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans Gz Gu)|intros addr H;change(memory z addr=memory s addr);rewrite Mz by (left;lia);apply Mu;left;lia]].
Qed.
Lemma chain_id_cursor {F}:@anchored_cursor F chain_id_field (heapEnd+214)(heapEnd+225).
Proof.
apply anchored_optional;[lia|].
eapply(anchored_pair_then (width_call(strlit "rlp_encode_word")_) _);[apply anchored_word|apply chain_empty_bytes];vm_compute;reflexivity.
Qed.
Import Qz20 Qz13b Qzc7.
Lemma chain_id_nonreturn {F}:@cannot_return F chain_id_field.
Proof.
intros s t v E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance empty_pair)) Skip,s)=(Some(panSem.Return v),t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;discriminate E. }
destruct(returning_sequence (width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"]) _ _ _ _ eq_refl E) as (u & _ & Tail).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Tail) as (z & _ & End).
pose proof(stores_finish empty_pair z eq_refl) as Ordinary;rewrite End in Ordinary;exact Ordinary.
Qed.
End Qz7c3.

Module Qz7c4.
Import Qz7b6.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz3d6 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Import Qz7c3 Qz3de Qz3d1 Qzd6 Qzc7 Qz99 Qz3c1 Qz2c1 Qz13b Qz20 Qza1.
Definition type_prefix:prog 64:=If(Cmp asm.NotEqual(loc "t")(Const(n2w 0)))
(Seq(Assign Local(strlit "start")(Op asm.Sub[loc "start";Const(n2w 1)]))(StoreByte(loc "start")(loc "t"))) Skip.
Lemma type_prefix_frame {F} (s t:state 64 F) (base start:word 64):
has_word s(strlit "start")start ->w2n base<w2n start ->
evaluate(type_prefix,s)=(None,t) ->globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof.
intros P Low E;unfold type_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;injection E as <-;auto. }
destruct(seq_done _ _ _ _ E) as (u & A & B);destruct(assignment_state _ _ _ _ A) as (val & Sub & ->).
cbn [eval loc OPT_MMAP] in Sub;rewrite P in Sub;injection Sub as <-.
set(dst:=(start-n2w 1)%w).
assert(Pos:w2n dst=w2n start-1) by (unfold dst;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n start);lia]).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "start")dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (loc "start") _ _ _ dst (w2n dst) 1 D ltac:(lia) B) as (_ & G & Mem).
split;[exact G|intros addr H;apply Mem;left;lia].
Qed.
Lemma type_prefix_noreturn {F}:@cannot_return F type_prefix.
Proof.
intros s t ret E;unfold type_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| |]|];try discriminate E;destruct(negb _);[|rewrite(evaluate_eqn Skip) in E;discriminate E].
lazymatch type of E with evaluate(?cmd,_)=_=>pose proof(stores_finish cmd s eq_refl) as X end;rewrite E in X;exact X.
Qed.
Lemma final_header_pair_frame {F} (s t:state 64 F) (base:word 64) ret:
code s=guest_table ->has_word s(strlit "body")(base+n2w 10)%w ->w2n base+20<dimword 64 ->
evaluate(finish_encoding,s)=(Some(panSem.Return ret),t) ->
(forall p,has_word s(strlit "p")p ->256<=w2n base ->w2n base+10<=w2n p<=heapEnd+225 ->encoded_transaction_result base ret) /\
(globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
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
unfold s1 in V;cbn [eval loc OPT_MMAP set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as <-.
set(dst:=(base+n2w 10-n2w width)%w).
assert(B10:w2n(base+n2w 10)%w=w2n base+10) by (apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+10-width) by (unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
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
destruct(seq_return_after type_prefix _ _ _ _ type_prefix_noreturn After) as (post & Tag & End).
destruct(type_prefix_frame (set_locals(locals at_start)done_) post base dst S ltac:(lia) Tag) as (Gt & Keep).
split.
{ intros p P Floor PosP.
assert(Ps:has_word at_start(strlit "p")p).
{ unfold at_start,s1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P. }
destruct(transaction_prefix_locals (set_locals(locals at_start)done_) post dst p S Ps Tag)as(Ppost & [AtDst|AtPrevious]).
- apply(finished_transaction_pair post _ base dst p ret AtDst Ppost Floor ltac:(lia) PosP End).
- assert(Previous:w2n(dst-n2w 1)%w=w2n dst-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(1<=w2n dst);lia]).
apply(finished_transaction_pair post _ base (dst-n2w 1)%w p ret AtPrevious Ppost Floor ltac:(lia) PosP End). }
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval post _) as [res|] in End;[|discriminate End];destruct(_ <=? _) in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gt (eq_trans Gh (f_equal snd Data)))|intros addr Low].
change(memory post addr=memory s addr);rewrite Keep by exact Low.
assert(Safe:w2n addr+8<=w2n dst) by lia;exact(eq_trans(Mem addr (or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qz7c4.

Module Qz7c5.
Import Qz7b6.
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
Import Qzf Qzd Qzb Qz1d5 Qz1e Qz3d4 Qz3dd Qz3d9 Qzd5.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz3b7 Qz7bd Qz7bb Qz7be Qz3dc Qz3d5 Qz3cc Qz1d0 Qz209 Qz1db Qz96 Qz171 Qz22.
Import Qz7bf Qz3db Qz7c0 Qz9b Qz8e.
Import Qz7c1 Qz7ba Qz7b9 Qz2a8 Qz3d6 Qz8a Qzb1 Qz1f Qz182 Qzb0.
Import Qz7c2.
Import Qz7c3 Qz3de Qz3d1 Qzd6 Qzc7 Qz99 Qz3c1 Qz2c1 Qz13b Qz20 Qza1.
Import Qz3b0 Qz7c4 Qz402 Qz3d8 Qz2c0.
Definition encoder_tail {F} cmd cap:=forall (s t:state 64 F) (base top p:word 64) ret,
mapped s ->has_word s(strlit "body")(base+n2w 10)%w ->has_word s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->w2n base+10<=w2n p ->encoded_transaction_result base ret) /\
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma prepend_frame {F} head tail a b:@cannot_return F head ->(forall (s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body")) ->
@anchored_cursor F head a b ->@encoder_tail F tail b ->@encoder_tail F (Seq head tail) a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(seq_return_after _ _ _ _ _ No E) as (u & H & End).
destruct(Head s u base top p M P Pos Hp Range H) as (q & Q & B & G & Mem).
assert(Bu:has_word u(strlit "body")(base+n2w 10)%w) by (unfold has_word;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret (mapped_preserved _ _ _ _ H M) Bu Q ltac:(lia) ltac:(rewrite G;exact Hp) Range End) as (Value & Gt & K).
split;[intros Lo Start;apply Value;lia|].
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma prepend_field {F} head tail a b:@cannot_return F head ->framed(strlit "body")head=true ->
@anchored_cursor F head a b ->@encoder_tail F tail b ->@encoder_tail F (Seq head tail) a.
Proof. intros No Fr;apply prepend_frame;[exact No|intros s t E;exact(framed_sound _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma prepend_ordinary {F} head tail a b:falls_through head=true ->framed(strlit "body")head=true ->
@anchored_cursor F head a b ->@encoder_tail F tail b ->@encoder_tail F (Seq head tail) a.
Proof. intros Fh;apply prepend_field;intros s t v E;exact(falls_through_sound _ Fh _ _ _ E). Qed.
Lemma sequence_assoc_eval {F} p q r (s:state 64 F):
evaluate(Seq p(Seq q r),s)=evaluate(Seq(Seq p q)r,s).
Proof.
rewrite (evaluate_eqn(Seq p _)),(evaluate_eqn(Seq(Seq p q)r));cbn [evaluate_body];rewrite !fix_clock_evaluate,(evaluate_eqn(Seq p q));cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(p,s)) as [[v|] u];[reflexivity|rewrite(evaluate_eqn(Seq q r));cbn [evaluate_body];rewrite fix_clock_evaluate;reflexivity].
Qed.
Lemma prepend_pair {F} call tail a b:falls_through call=true ->framed(strlit "body")call=true ->
@anchored_cursor F (Seq call cursor_advance) a b ->@encoder_tail F tail b ->@encoder_tail F (Seq call(Seq cursor_advance tail)) a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite sequence_assoc_eval in E.
eapply(prepend_ordinary (Seq call cursor_advance) tail a b);[cbn [falls_through];rewrite Fall;reflexivity|cbn [framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Lemma chain_id_keeps_body {F} (s t:state 64 F):evaluate(chain_id_field,s)=(None,t) ->
FLOOKUP(locals t)(strlit "body")=FLOOKUP(locals s)(strlit "body").
Proof.
intro E;change(evaluate(If(Cmp asm.Equal(loc "mode")(Const(n2w 2)))(Seq(width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"])(Seq cursor_advance empty_pair)) Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as [[[v]| |]|];try discriminate E;destruct(negb _).
2:{ rewrite(evaluate_eqn Skip) in E;injection E as <-;reflexivity. }
destruct(seq_done _ _ _ _ E) as (a & Call & R);destruct(seq_done _ _ _ _ R) as (b & Adv & Empty).
destruct(seq_done _ _ _ _ Empty) as (c & Byte & Last);destruct(seq_done _ _ _ _ Last) as (d & Byte2 & Inc).
rewrite(framed_sound (strlit "body") (Assign Local(strlit "p")(increment(strlit "p")(n2w 2))) eq_refl _ _ _ Inc Logic.I),
(store_byte_locals _ _ _ _ Byte2),(store_byte_locals _ _ _ _ Byte),(framed_sound (strlit "body") cursor_advance eq_refl _ _ _ Adv Logic.I).
exact(framed_sound (strlit "body") (width_call(strlit "rlp_encode_word")[loc "p";loc "chain_id"]) eq_refl _ _ _ Call Logic.I).
Qed.
Lemma encoder_after_calldata {F}:@encoder_tail F after_calldata (heapEnd+31).
Proof.
apply(prepend_ordinary access_field _ _ (heapEnd+40));[reflexivity|reflexivity|apply anchor_field_cursor,optional_cursor;[lia|apply access_call_cursor]|].
apply(prepend_ordinary blob_field _ _ (heapEnd+82));[reflexivity|reflexivity| |].
- apply anchored_optional;[lia|];eapply(anchored_pair_then (put_scalar _) _);[apply anchored_scalar;vm_compute;reflexivity|].
apply(anchored_list_call _ _ _ (strlit "buf")(strlit "n") blob_writer);[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply blob_list_output].
- apply(prepend_ordinary auth_field _ _ (heapEnd+115));[reflexivity|reflexivity| |].
+ apply anchored_optional;[lia|];apply(anchored_list_call _ _ _ (strlit "recs")(strlit "n") auth_writer);
[vm_compute;reflexivity|discriminate|discriminate|vm_compute;reflexivity|apply auth_list_output].
+ apply(prepend_ordinary signature_field _ _ (heapEnd+214));[reflexivity|reflexivity|apply signature_cursor|].
apply(prepend_frame chain_id_field _ _ (heapEnd+225));[apply chain_id_nonreturn|apply chain_id_keeps_body|apply chain_id_cursor|].
intros s t base top p ret M B P Pos Hp Range E.
assert(Fit:w2n base+20<dimword 64)by(assert(w2n heap_limit+20<dimword 64)by(vm_compute;reflexivity);lia).
destruct(final_header_pair_frame s t base ret (proj1 M) B Fit E)as[Result Frame].
split;[intros Low Start;apply(Result p P Low);lia|exact Frame].
Qed.
End Qz7c5.

Module Qz7c6.
Import Base.
Import string.
Import words alignment.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qz1d0 Qzb Qzaf Qz25e Qz337 Qz339 Qz7a9 Qz7aa Qz7c5.
Open Scope N_scope.
Local Opaque evaluate.

Theorem paired_prefix_arenas {F} (root:prog 64) (start s v u:state 64 F) a b tail tag:
pair_tag a b=Some tag -> code s=guest_table ->guest_arenas s ->
reached root start (Seq a (Seq b tail)) s ->
(forall scratch frame,
eval s (scratch_operand tag)=Some(ValWord scratch) ->eval s (frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
evaluate(a,s)=(None,v) ->evaluate(b,v)=(None,u) ->
reached root start tail u /\guest_arenas u.
Proof.
intros Match Code Arenas Site Marks First Second.
split.
- eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)].
- apply(completed_pair_arenas tag s u Code Arenas Marks).
rewrite <-(pair_tag_sound a b tag Match);rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,First;exact Second.
Qed.

Lemma reached_paired_prefix {F} root (start s:state 64 F) a b tail tag :
pair_tag a b=Some tag ->reached root start (Seq a (Seq b tail)) s ->
reached root start (release_call (strlit "scratch_release") (scratch_operand tag)) s.
Proof.
intros Match Site.
pose proof(pair_tag_sound a b tag Match) as Eq;unfold restore_pair in Eq;injection Eq as A _.
rewrite <-A;eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qz7c6.

Module Qz7c7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qzb Qzaf Qz337 Qz339 Qz33b Qz25e.
Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz30a Qz2e9.

Lemma resuming_release_call {F} f key arg (s t:state 64 F) r:
release_entry f key ->code s=guest_table ->
evaluate(release_call f arg,s)=(r,t) ->heap_resumes r ->r=None.
Proof.
intros Decl Code Run Resumes.
unfold release_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(OPT_MMAP _ _) as [values|] eqn:Args;[|injection Run as <- _;contradiction].
destruct(lookup_code _ _ _) as [[body [ls sh]]|] eqn:L;[|injection Run as <- _;contradiction].
destruct(clock s=?0) eqn:Clock;[injection Run as <- _;contradiction|].
rewrite fix_clock_evaluate in Run.
rewrite Code in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl L) as (mark & _ & W & ->).
destruct(evaluate(release_stmt key,_)) as [[result|] u] eqn:Body.
- rewrite(evaluate_eqn(release_stmt key)) in Body;cbn [release_stmt evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
rewrite(evaluate_eqn(Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
change(FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "m")=Some(ValWord mark)) in W;rewrite W in Body.
destruct(is_valid_value _ _ _ _).
+ rewrite evaluate_eqn in Body;cbn [evaluate_body eval] in Body;destruct(_<=?_) in Body;
injection Body as <- _;cbn [shape_of] in Run;repeat (destruct(negb _) in Run);injection Run as <- _;try contradiction;reflexivity.
+ injection Body as <- _;injection Run as <- _;contradiction.
- injection Run as <- _;contradiction.
Qed.
End Qz7c7.

Module Qz7c8.
Import Base.
Import panLang.
Import panSem panProps.
Import Qzf Qz30a Qz337 Qz7a9 Qz7c7.
Local Opaque evaluate.

Lemma restore_pair_resumes {F} tag (s t:state 64 F) r:
code s=guest_table -> evaluate(restore_pair tag,s)=(r,t) ->heap_resumes r ->r=None.
Proof.
intros Code Run Resume.
unfold restore_pair in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(release_call _ _,s)) as [[first|] u] eqn:A.
- injection Run as <- <-;discriminate(resuming_release_call _ _ _ _ _ _ scratch_release_decl Code A Resume).
- exact(resuming_release_call _ _ _ _ _ _ frame_release_decl
(eq_trans(evaluate_code_invariant _ _ _ _ A) Code) Run Resume).
Qed.
End Qz7c8.

Module Qz7c9.
Import Base.
Import words alignment.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qz1d0 Qzb Qz30a Qz466 Qz468 Qzaf Qz25e Qz339 Qz7a9 Qz7aa Qz7c6 Qz7c8 Qz7c5.
Open Scope N_scope.
Local Opaque evaluate.




Lemma paired_end_post {F} (s:state 64 F) a b tag lower:
pair_tag a b=Some tag ->code s=guest_table ->
(forall scratch frame, eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->
global_post arena_globals lower (Seq a b) s.
Proof.
intros Tag Code Words r t Run Resume _ Range.
rewrite (pair_tag_sound _ _ _ Tag) in Run.
pose proof(restore_pair_resumes _ _ _ _ Code Run Resume) as ->.
exact(completed_pair_arenas _ _ _ Code Range Words Run).
Qed.
End Qz7c9.

Module Qz7ca.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30e.
Import Qz466 Qz30f Qz30d Qz467 Qzaf Qz1ee Qz2e9 Qz259.
Import Qz468 Qz463 Qz469.
Import Qz248.
Local Opaque guest_table guestAst evaluate.
Import alignment.
Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz339 Qz7c8 Qz7c5 Qz25e.

Definition unpaired_releases_from {F} root (start:state 64 F) lower:=forall p s f args b ls sh,
complete_pairs p=true ->
reached root start p s ->calls_here p f args ->Qz1d0.entry_call s f args b ls sh ->
lower<=clock s ->guest_arenas s ->release_mark_ok f(set_locals ls(dec_clock s)).

Definition saved_pair_words {F} root (start:state 64 F) lower:=forall tag s scratch frame,
reached root start (release_call (strlit "scratch_release") (scratch_operand tag)) s ->
lower<=clock s ->
eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.

Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:unpaired_releases_from root start lower.
Lemma paired_writer_post p s q u:complete_pairs p=true ->reached root start p s ->enters_arena_writer p s q u ->
global_post arena_globals lower q u.
Proof.
intros Complete Site (f & args & ls & sh & In & Here & Enter & ->) r t E Ok Low Arena.
pose proof(path_code _ _ Code _ _ Site) as C;destruct Enter as (vs & A & L & Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in Raw;[injection Raw as <- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f) in X;[|exact In];unfold all_writer_exits in X;rewrite D in X.
pose proof(writer_exit_sound _ false X _ _ _ E) as Exit.
pose proof(evaluate_clock _ _ _ _ E) as TimeAfter;change(clock t<=clock s-1) in TimeAfter.
refine(primitive_resume_arenas f vs body ls sh (dec_clock s)t r In Lookup C (eq_trans(path_base_address _ _ _ _ Site) Base) Arena
(Release p s f args body ls sh Complete Site Here (ex_intro _ vs(conj A(conj L Time))) ltac:(lia) Arena) E _).
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.

Hypothesis PairWords:saved_pair_words root start lower.

Theorem paired_arena_post x:
reached root start (fst x)(snd x) ->directly_safe(fst x) ->complete_pairs(fst x)=true ->
global_post arena_globals lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal Complete;pose proof(path_code _ _ Code _ _ Site) as C.
destruct(classical_dec(pair_prefix p)) as [Pair|Unpaired].
- destruct Pair as [a b tag Match|a b tail tag Match].
+ intros r t Run Ok Low Range.
assert(Time:lower<=clock s) by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(At:reached root start (release_call(strlit "scratch_release")(scratch_operand tag))s).
{ pose proof(pair_tag_sound _ _ _ Match) as Eq;unfold restore_pair in Eq;injection Eq as A _.
rewrite <-A;eapply reached_child;[exact Site|apply seq_left_run]. }
exact(paired_end_post s a b tag lower Match C (fun scratch frame=>PairWords tag s scratch frame At Time) r t Run Ok Low Range).
+ intros r t Run Ok Low Range.
assert(Time:lower<=clock s) by(pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(reached_paired_prefix _ _ _ _ _ _ _ Match Site) as At.
rewrite sequence_assoc_eval in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
pose proof(pair_tag_sound a b tag Match) as Forms.
destruct(evaluate(Seq a b,s)) as [[err|] u] eqn:Both.
* injection Run as <- <-;rewrite Forms in Both;discriminate(restore_pair_resumes _ _ _ _ C Both Ok).
* rewrite evaluate_eqn in Both;cbn [evaluate_body] in Both;rewrite fix_clock_evaluate in Both.
destruct(evaluate(a,s)) as [[err|] v] eqn:A;[discriminate|].
destruct(paired_prefix_arenas _ _ _ _ _ _ _ _ _ Match C Range Site (fun scratch frame=>PairWords tag s scratch frame At Time) A Both) as [R Arenas].
assert(Decreases:eval_lt(tail,u)(Seq a(Seq b tail),s)).
{ pose proof(child_decreases _ _ _ _ (seq_right_run a (Seq b tail) s v A)).
pose proof(child_decreases _ _ _ _ (seq_right_run b tail v u Both)).
unfold eval_lt in *;cbn [fst snd] in *;lia. }
assert(Safe:directly_safe tail).
{ intros k In;specialize(Normal k In);cbn [keeps_key] in Normal;apply Bool.andb_true_iff in Normal as [_ N];apply Bool.andb_true_iff in N;tauto. }
cbn [complete_pairs] in Complete;rewrite Match in Complete.
exact(IH(tail,u) Decreases R Safe Complete r t Run Ok Low Arenas).
- apply(global_step_post arena_fields arena_globals same_arena_globals lower p s C Normal).
intros q u Edge;destruct(arena_child_class p s q u Edge C Normal) as [Safe|W].
+ exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe
(complete_children _ _ _ _ C Complete Unpaired Edge)).
+ exact(paired_writer_post _ _ _ _ Complete Site W).
Qed.
End Post.
End Qz7ca.

Module Qz7cb.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30e.
Import Qz466 Qz30f Qz30d Qz467 Qzaf Qz1ee Qz2e9 Qz259.
Import Qz468 Qz463 Qz469.
Import Qz248.
Local Opaque guest_table guestAst evaluate.
Import alignment.
Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz339 Qz7c8 Qz7c5 Qz25e.

Import Qz7ca.

Section Child.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:unpaired_releases_from root start lower.
Hypothesis Saved:saved_pair_words root start lower.

Lemma ordinary_arena_child_post p s q u:
reached root start p s ->directly_safe p ->complete_pairs p=true ->~pair_prefix p ->
child_run p s q u ->global_post arena_globals lower q u.
Proof.
intros Site Safe Complete Ordinary Edge.
pose proof(path_code _ _ Code _ _ Site) as C.
destruct(arena_child_class p s q u Edge C Safe) as [Child|Writer].
- exact(paired_arena_post root start lower Code Base Standalone Saved (q,u)
(reached_child _ _ _ _ _ _ Site Edge) Child (complete_children _ _ _ _ C Complete Ordinary Edge)).
- exact(paired_writer_post root start lower Code Base Standalone _ _ _ _ Complete Site Writer).
Qed.

Lemma ordinary_arena_child_range p s q u:
reached root start p s ->directly_safe p ->complete_pairs p=true ->~pair_prefix p ->
(lower<=clock s ->guest_arenas s) ->child_run p s q u ->
lower<=clock u ->guest_arenas u.
Proof.
intros Site Pure Checked Ordinary Range Edge Low.
specialize(Range(N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (seq_left_run _ _ _) _ _ H I Low Range).
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(ordinary_arena_child_post _ _ _ _ Site Pure Checked Ordinary (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
End Child.
End Qz7cb.

Module Qz7cc.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30e.
Import Qz466 Qz30f Qz30d Qz467 Qzaf Qz1ee Qz2e9 Qz259.
Import Qz468 Qz463 Qz469.
Import Qz248.
Local Opaque guest_table guestAst evaluate.
Import alignment.
Import Qz46b Qz7aa Qz7ac Qz7a9 Qz7c6 Qz7c9 Qz337 Qz339 Qz7c8 Qz7c5 Qz25e.

Import Qz7ca.

Import Qz7cb Qz7ad.

Section PairedObserver.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Variable observer:prog 64->bool.
Hypothesis Closed:forallb(excluded_entry observer arena_family)(functions guestAst)=true.
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Standalone:unpaired_releases_from root start lower.
Hypothesis Saved:saved_pair_words root start lower.
Hypothesis FrameCall:forall tag,observer(frame_restore tag)=false.
Hypothesis FrameSeq:forall tag tail,observer(Seq(frame_restore tag)tail)=false.
Let Good (s:state 64 F):=lower<=clock s ->guest_arenas s.
Let Outside p:=excludes_site observer arena_family p=true.
Inductive arena_path_state:prog 64->state 64 F->Prop:=
|arena_ordinary p s:directly_safe p ->complete_pairs p=true ->Good s ->arena_path_state p s
|arena_excluded p s:Outside p ->arena_path_state p s
|arena_scratch tag s:Good s ->arena_path_state(scratch_restore tag)s
|arena_frame tag s:arena_path_state(frame_restore tag)s
|arena_between tag tail before s:
reached root start(scratch_restore tag)before ->
evaluate(scratch_restore tag,before)=(None,s) ->
Good before ->directly_safe tail ->complete_pairs tail=true ->
arena_path_state(Seq(frame_restore tag)tail)s.

Lemma arena_release_body_outside tag (s u:state 64 F) q:
code s=guest_table ->
(child_run(scratch_restore tag)s q u \/ child_run(frame_restore tag)s q u) ->
Outside q.
Proof.
intros C [A|B].
- destruct(release_child_is_body _ _ _ _ _ A) as (ls & sh & Enter).
exact(excluded_body observer arena_family Closed _ _ _ _ _ _ C Enter eq_refl).
- destruct(release_child_is_body _ _ _ _ _ B) as (ls & sh & Enter).
exact(excluded_body observer arena_family Closed _ _ _ _ _ _ C Enter eq_refl).
Qed.

Lemma arena_path_step p s q u:
reached root start p s ->arena_path_state p s ->child_run p s q u ->arena_path_state q u.
Proof.
intros At Track Step;pose proof(path_code _ _ Code _ _ At) as C.
destruct Track as [p s Safe Complete Range|p s X|tag s Range|tag s|tag tail before s Scratch First Range Safe Complete].
- destruct(classical_dec(pair_prefix p)) as [Pair|Ordinary].
+ destruct(paired_prefix_forms _ Pair) as (tag & [->|(tail & ->)]).
* destruct(seq_child_cases _ _ _ _ _ Step) as [[-> ->]|[-> _]].
-- exact(arena_scratch tag s Range).
-- apply arena_frame.
* destruct(seq_child_cases _ _ _ _ _ Step) as [[-> ->]|[-> First]].
-- exact(arena_scratch tag s Range).
-- apply(arena_between tag tail s u).
++ eapply reached_child;[exact At|apply seq_left_run].
++ exact First.
++ exact Range.
++ intros k In;specialize(Safe k In);cbn [keeps_key] in Safe;apply Bool.andb_true_iff in Safe as [_ R];apply Bool.andb_true_iff in R;tauto.
++ cbn [complete_pairs] in Complete;rewrite pair_tag_canonical in Complete;exact Complete.
+ destruct(arena_child_class p s q u Step C Safe) as [Child|Writer].
* refine(arena_ordinary q u Child (complete_children _ _ _ _ C Complete Ordinary Step) _).
exact(ordinary_arena_child_range root start lower Code Base Standalone Saved p s q u At Safe Complete Ordinary Range Step).
* destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
apply arena_excluded;exact(excluded_body observer arena_family Closed _ _ _ _ _ _ C Enter (arena_writer_allowed f W)).
- apply arena_excluded;exact(exclusion_step observer arena_family Closed _ _ _ _ C Step X).
- apply arena_excluded;apply(arena_release_body_outside tag s u q C);auto.
- apply arena_excluded;apply(arena_release_body_outside tag s u q C);auto.
- destruct(seq_child_cases _ _ _ _ _ Step) as [[-> ->]|[-> Second]].
+ apply arena_frame.
+ apply(arena_ordinary tail u Safe Complete).
intros Low.
assert(Le:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ First);pose proof(evaluate_clock _ _ _ _ Second);lia. }
apply(completed_pair_arenas tag before u (path_code _ _ Code _ _ Scratch) (Range Le)).
* intros a b A B;exact(Saved tag before a b Scratch Le A B).
* unfold restore_pair;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;unfold scratch_restore in First;rewrite First;exact Second.
Qed.

Theorem paired_observer_range:
directly_safe root ->complete_pairs root=true ->guest_arenas start ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->guest_arenas s.
Proof.
intros Safe Complete Init p s Path Mark Low.
assert(Track:arena_path_state p s).
{ clear Mark Low;induction Path;[exact(arena_ordinary root start Safe Complete (fun _=>Init))|eapply arena_path_step;eassumption]. }
destruct Track as [p s _ _ V|p s X|tag s V|tag s|tag tail before s _ _ _ _ _];try exact(V Low).
- pose proof(excluded_reach observer arena_family Closed p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
- rewrite FrameCall in Mark;discriminate.
- rewrite FrameSeq in Mark;discriminate.
Qed.
End PairedObserver.
End Qz7cc.

Module Qz7cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Lemma after_init_pairs:complete_pairs after_mem_init=true.
Proof. vm_compute;reflexivity. Qed.

Theorem paired_source_arena {F} observer (s u:state 64 F) p lower:
(forallb(excluded_entry observer arena_family)(functions guestAst)=true) ->
(forallb(excluded_entry observer init_only)(functions guestAst)=true) ->
observer Qz15.entry_call=false ->
observer (Seq first_initializer after_mem_init)=false ->
excludes_site observer init_only first_initializer=true ->
(forall tag,observer(frame_restore tag)=false) ->
(forall tag tail,observer(Seq(frame_restore tag)tail)=false) ->
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call s lower ->
saved_pair_words Qz15.entry_call s lower ->
observer p=true ->reached Qz15.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
intros Closed InitClosed Entry Top InitExcluded Frame Slice M Base Standalone Saved Mark Path Low.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[congruence|].
inversion Edge2;subst.
- pose proof(excluded_reach observer init_only InitClosed first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) InitExcluded More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as A;
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
refine(paired_observer_range after_mem_init a lower observer Closed (eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M))
(eq_trans BaseA Base) _ _ Frame Slice post_init_arena_frame after_init_pairs A p u More Mark Low) end.
+ intros sub v f args b ls0 sh Check Site Here Enter Before Range;eapply(Standalone sub v f args b ls0 sh Check);[|exact Here|exact Enter|exact Before|exact Range].
refine(reached_trans _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
+ intros tag v scratch frame Site Before Scratch Fm;eapply(Saved tag v scratch frame);[|exact Before|exact Scratch|exact Fm].
refine(reached_trans _ _ _ _ _ _ _ Site);eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2].
Qed.
Import Qz773 Qz747 Qz470.
Definition frame_release_statement (p:prog 64):bool:=
match p with panLang.Call _ f _=>bool_decide(f=strlit "frame_mem_release")|_=>false end.
Definition paired_consumer p:=
match p with Seq a _=>negb(frame_release_statement a) | _=>negb(frame_release_statement p) end &&
(frame_observer p || trie_arena_site p || child_capture_site p).
Example consumer_excludes_writers:forallb(excluded_entry paired_consumer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example consumer_excludes_initializers:forallb(excluded_entry paired_consumer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem consumer_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call s lower ->
saved_pair_words Qz15.entry_call s lower ->
paired_consumer p=true ->reached Qz15.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena paired_consumer s u p lower consumer_excludes_writers consumer_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qz7cd.

Module Qz7ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Import Qz1dd Qz206 Qz207.
Import Qz7cc Qz7ca Qz7aa Qz7ad.
Import Qz7cd Qz7b5 Qz34b Qz348 Qzb0 Qz5ec Qz9b Qz339.
Import alignment.

Definition message_entry_observer (p:prog 64):bool:=match p with
|Seq panLang.Skip (DecCall k One f [panLang.Const n] _)=>
bool_decide(k=strlit "out") && bool_decide(f=strlit "alloc") && bool_decide(n=n2w 96)
|_=>false end.
Example message_entry_excludes_writers:forallb(excluded_entry message_entry_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example message_entry_excludes_setup:forallb(excluded_entry message_entry_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem message_entry_arenas {F}(start s:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start message_wrapper s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Bound.
refine(paired_source_arena message_entry_observer start s message_wrapper lower message_entry_excludes_writers message_entry_excludes_setup
eq_refl eq_refl _ _ _ M B U P eq_refl At Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Lemma returning_binding_consumes_clock {F} key shape f args body (s t:state 64 F) value:
evaluate(DecCall key shape f args body,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate].
destruct(lookup_code _ _ _) as [[p [ls rt]]|];[|discriminate].
destruct(clock s=?0) eqn:Tick;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [[r|]u] eqn:Alloc;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(body,_)) as [r fin] eqn:Tail;intros Run;injection Run as _ <-.
pose proof(evaluate_clock _ _ _ _ Alloc) as A;pose proof(evaluate_clock _ _ _ _ Tail) as B.
cbn [set_locals set_var clock dec_clock set_clock] in *;lia.
Qed.

Lemma message_wrapper_consumes_clock {F} (s t:state 64 F) value:
evaluate(message_wrapper,s)=(Some(panSem.Return value),t) ->clock t<clock s.
Proof.
intro Run;rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
eapply returning_binding_consumes_clock;exact Run.
Qed.
End Qz7ce.

Module Qz7cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qzb Qz1d0 Qz30f Qz306 Qz30c Qz5d7 Qz5d6 Qz5d4 Qz5d5 Qz30a Qz248 Qz5d1 Qz5d8 Qz34b Qz348 Qz2e9 Qz9b Qzb0.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Example output_suffix_floor_checks:
check_marks [] allocated_result_body=true /\ writes_other_heap allocated_result_body=true /\
excludes_site mem_init_mark after_fork_routine allocated_result_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma returned_output_suffix_floor {F} (start t:state 64 F) value low:
code start=guest_table ->pointer_property(above_floor low)start ->
evaluate(allocated_result_body,start)=(Some(panSem.Return value),t) ->
pointer_property(above_floor low)t.
Proof.
intros C Init Run;destruct output_suffix_floor_checks as (Marks & Pure & NoInitCode).
assert(NoInit:forall p s args,reached allocated_result_body start p s ->calls_here p(strlit "mem_init")args ->False).
{ intros p s args At Here.
pose proof(excluded_reach _ _ (proj1(proj2 output_floor_checks)) _ _ _ _ C NoInitCode At) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent. }
assert(Saved:saved_floor_from allocated_result_body start low 0).
{ apply(all_saved_floors _ _ _ C Marks);intros lower Earlier k sh tail u At Bound.
exact(reached_pointer_property allocated_result_body start lower (above_floor low) C
(reachable_floor_writer allocated_result_body start low C NoInit lower Earlier)
heap_observer observer_table Init Pure _ _ At eq_refl Bound). }
exact(pointer_run_post allocated_result_body start 0 (above_floor low) C
(reachable_floor_writer allocated_result_body start low C NoInit 0 Saved)
(allocated_result_body,start) (reached_root _ _) Pure _ _ Run Logic.I (N.le_0_l _) Init).
Qed.

Theorem returned_message_heap_floor {F}(s t:state 64 F) out:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) ->
w2n out<=scratchStart ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
pointer_property(above_floor(w2n out+96))t.
Proof.
intros C Heap Limit Run.
rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & u & fin & Args & Look & Alloc & Tail & ->).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (bytes & Vals & Arg & ->).
change(Some[ValWord(n2w 96:word 64)]=Some vs) in Args;rewrite Vals in Args;injection Args as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) u (n2w 96) val C Arg Alloc)
as (base & At & Fits & Hi & -> & _ & Changed).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Heap in At;injection At as Eq;subst base.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Entry:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
assert(Above:pointer_property(above_floor(w2n out+96))entry).
{ unfold pointer_property,above_floor,entry;cbn [set_locals set_var globals];rewrite Changed,FLOOKUP_UPDATE.
exists(heap_next out(n2w 96));split;[reflexivity|].
apply Fits in Limit;exact(conj Limit Hi). }
exact(returned_output_suffix_floor entry fin (ValWord out) (w2n out+96) Entry Above Tail).
Qed.

Import Qz7ce Qz339 Qz7ad Qz7ca Qz1dd Qz1e.
Import alignment.
End Qz7cf.

Module Qz7d0.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qz1d0 Qz1dd Qzb Qz34e Qz7ad Qz339 Qz7a9 Qz15 Qz7ae Qz8e.
Local Opaque evaluate guest_table.

Example system_frame_pair_exact:system_frame_pair=restore_pair system_pair.
Proof. vm_compute;reflexivity. Qed.
Example system_copy_is_not_pair:system_return_copy<>system_frame_pair.
Proof. vm_compute;discriminate. Qed.
Example system_copy_keeps_out:framed (strlit "out") system_return_copy=true.
Proof. vm_compute;reflexivity. Qed.

Theorem reached_system_retention {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(scratch_restore system_pair)s ->
exists before,reached Qz15.entry_call start system_return_copy before /\
reached Qz15.entry_call start system_copy_then_pair before /\
evaluate(system_return_copy,before)=(None,s) /\
FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals before)(strlit "out").
Proof.
intros C At;destruct system_pair_ancestry as [Pair Copy].
destruct(recover_sole_parent _ _ _ _ _ Pair C At eq_refl) as (u & PairAt & Edge).
rewrite system_frame_pair_exact in Edge;unfold restore_pair in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge) as [[_ ->]|[Bad _]];[|discriminate Bad].
destruct(recover_sole_parent _ _ _ _ _ Copy C PairAt eq_refl) as(v & AtCopy & Move).
rewrite system_copy_pair_shape in Move.
destruct(seq_child_cases _ _ _ _ _ Move) as [[Eq _]|[_ Run]].
- exfalso;apply system_copy_is_not_pair;symmetry;exact Eq.
- exists v;split.
+ rewrite system_copy_pair_shape in AtCopy;eapply reached_child;[exact AtCopy|apply seq_left_run].
+ split;[exact AtCopy|split;[exact Run|exact(framed_sound _ _ system_copy_keeps_out _ _ _ Run Logic.I)]].
Qed.
End Qz7d0.

Module Qz7d1.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzf Qzd Qzb Qz1d0 Qz1e Qz13b Qz3fa Qz171 Qzd5 Qz1b8 Qz7ae Qz8a Qz9b Qzb0 Qz96 Qzc4 Qzc7 Qz22 Qz9c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition retention_len:=Var Local(strlit "system_ret_n"):exp 64.
Definition retention_dst:=Var Local(strlit "system_ret"):exp 64.
Definition retention_output off:=Op Add[Var Local(strlit "out");panLang.Const(n2w off)]:exp 64.
Definition retention_copy_call:=panLang.Call(Some(None,None))(strlit "memcpy")
[retention_dst;panLang.Load One(retention_output 40);retention_len].
Definition retention_store:=Store(retention_output 40)retention_dst.
Definition retention_positive:=DecCall(strlit "system_ret")One(strlit "alloc")
[Op Add[retention_len;panLang.Const(n2w 8)]] (Seq retention_copy_call retention_store).
Example retention_checked:system_return_copy=
If(Cmp asm.Lower (panLang.Const(n2w 0))retention_len) retention_positive panLang.Skip.
Proof. vm_compute;reflexivity. Qed.

Lemma lookup_copy_parameters (table:fmap funname (list(varname*shape)*(prog 64*shape))) params body rt f (dst:word 64)(src:panSem.v 64)(len:word 64) ls sh p:
FLOOKUP table f=Some(params,(body,rt)) ->
lookup_code table f [ValWord dst;src;ValWord len]=Some(p,(ls,sh)) ->
p=body /\ls=FUPDATE_LIST FEMPTY (List.combine (List.map fst params)[ValWord dst;src;ValWord len]).
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_&&_)%bool;[|discriminate].
intros [= <- <- _];split;reflexivity.
Qed.

Example installed_retention_memcpy:
FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma completed_copy_discard {F} dst_exp src_exp len_exp (s t:state 64 F) dst len:
mapped s ->eval s dst_exp=Some(ValWord dst) ->eval s len_exp=Some(ValWord len) ->
w2n dst<=scratchStart ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")[dst_exp;src_exp;len_exp],s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(w2n len) /\locals t=locals s.
Proof.
intros M D N Size Run;pose proof(proj1 M) as C.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
cbn [OPT_MMAP] in Args;rewrite D,N in Args;destruct(eval s src_exp) as [src|];[injection Args as <-|discriminate].
rewrite C in Look.
destruct(lookup_copy_parameters _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look) as [-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Dst:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Len:has_word entry(strlit "n")len) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(ME:mapped entry) by exact M.
assert(Fit:copy_frontier dst+32<dimword 64).
{ assert(Hi:scratchStart<=heapEnd+31) by(vm_compute;discriminate || reflexivity).
assert(Max:copy_frontier dst<=heapEnd+31) by(unfold copy_frontier;apply N.max_lub;lia).
assert(Cap:heapEnd+63<dimword 64) by(vm_compute;reflexivity).
lia. }
pose proof(completed_memcpy_length entry z dst len val ME Dst Len ltac:(lia) Call) as End.
split;[|reflexivity];change(unchanged_around_bytes entry z(w2n dst)(w2n len)).
apply(copied_range entry z dst (w2n len) val Dst);[rewrite n2w_w2n;exact Len|lia|lia|exact Call].
Qed.

Import Qz2e9.
Theorem system_retention_protects_marks {F}(s t:state 64 F) out hp:
mapped s ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(system_return_copy,s)=(None,t) ->
forall off,off=80 \/off=88 ->gas_cell t out off=gas_cell s out off.
Proof.
intros M Out Heap Before High Run off Off.
rewrite retention_checked,evaluate_eqn in Run;cbn [evaluate_body eval] in Run.
destruct(eval s retention_len) as [[[len]| | ]|] eqn:Len;try discriminate Run.
cbn [ValWord] in Run;destruct(negb _) eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. }
destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Alloc & Rest & ->).
pose proof(proj1 M) as Code.
rewrite Code in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as (bytes & _ & Arg & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as CZ.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z bytes val Code Arg Alloc)
as (dst & H & Fits & Bound & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst)) in H;rewrite Heap in H;injection H as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st) in * end.
destruct(seq_done _ _ _ _ Rest) as (mid & Copy & Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Alloc);exact M. }
assert(Dst:eval copy_start retention_dst=Some(ValWord hp)).
{ unfold copy_start;cbn [retention_dst eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start retention_len=Some(ValWord len)).
{ unfold copy_start;cbn [retention_len eval lookup_kvar set_var set_locals locals] in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(completed_copy_discard retention_dst _ retention_len copy_start mid hp len Mcopy Dst Ln High Copy)
as (Outside & Loc).
assert(OutM:has_word mid(strlit "out")out).
{ unfold has_word;rewrite Loc;unfold copy_start;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(retention_output 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold retention_output;exact(increment_eval mid _ _ (n2w 40) OutM). }
assert(Value:eval mid retention_dst=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(stored_word _ _ _ _ _ _ OutAt Value Store) as (_ & _ & Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
unfold gas_cell;change(memory u(out+n2w off)%w=memory s(out+n2w off)%w).
rewrite Other.
- rewrite Outside.
+ unfold copy_start;change(memory z(out+n2w off)%w=memory s(out+n2w off)%w);exact(f_equal (fun m=>m(out+n2w off)%w) Mem).
+ left;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz7d1.

Module Qz7d2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qz1e Qzb Qz1d0 Qz1dd Qz30f Qz30a Qz5d6 Qz5d4 Qz5d7 Qz248 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz348 Qz34b Qz7ce Qz7cf Qz7ae Qz7d0 Qz7d1 Qz339 Qz7ad Qz7ca Qz15 Qz12c Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz7b0 Qz5d5 Qz30c Qz9b Qz1e3.
Lemma observed_output_floor {F} observer tail (caller s:state 64 F) p low:
(forallb(excluded_entry observer Qz5d5.writer_family)(functions guestAst)=true) ->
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
forallb(excluded_entry incorporation_factory Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz7d2.

Module Qz7d3.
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
Import Qzf Qzd Qzb Qzb0 Qz8a Qz2e9 Qz9b Qz3c6.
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
End Qz7d3.

Module Qz7d4.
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
Import Qzf Qzd Qzb Qzb0 Qz8a Qz2e9 Qz9b Qz3c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7d3 Qz1d6 Qz99 Qz136 Qz137 Qzd9 Qzc7 Qz355 Qz422 Qzd5.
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
End Qz7d4.

Module Qz7d5.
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
Import Qzf Qzd Qzb Qzb0 Qz8a Qz2e9 Qz9b Qz3c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7d3 Qz1d6 Qz99 Qz136 Qz137 Qzd9 Qzc7 Qz355 Qz422 Qzd5.
Import Parameters.

Import Qz7d4.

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
End Qz7d5.

Module Qz7d6.
Import Base.
Import words.
Import panSem.
Import Qz3c6 Qz12c Qz96.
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
End Qz7d6.

Module Qz7d7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qz1e Qzb Qz1d0 Qz1dd Qz30f Qz30a Qz5d6 Qz5d4 Qz5d7 Qz248 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz348 Qz34b Qz7ce Qz7cf Qz7ae Qz7d0 Qz7d1 Qz339 Qz7ad Qz7ca Qz15 Qz12c Qz2ef.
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
reached Qz15.entry_call start(scratch_restore system_pair)s ->
unpaired_releases_from Qz15.entry_call start (clock s+1) ->
saved_pair_words Qz15.entry_call start (clock s+1) ->
exists before out entry returned,
reached Qz15.entry_call start message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
clock before<=clock returned /\
reached Qz15.entry_call start system_copy_then_pair before /\
reached Qz15.entry_call start system_return_copy before /\
evaluate(system_return_copy,before)=(None,s) /\
has_word before(strlit "out")out /\has_word s(strlit "out")out /\
(forall off,off=80 \/off=88 ->gas_cell s out off=gas_cell before out off).
Proof.
intros M B At Earlier Saved;pose proof(proj1 M) as C.
destruct(reached_system_retention start s C At) as (before & CopyAt & ParentAt & Copy & Slots).
destruct(output_trace_reached Qz15.entry_call start C eq_refl eq_refl _ _ ParentAt) as (flag & Check & Trace).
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
End Qz7d7.

Module Qz7d8.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzf Qzd Qzb Qz1d0 Qz1dd Qz1e3 Qz1e Qz15 Qz30f Qz7b0 Qz7d2 Qz7ca Qz7d3 Qz7d5 Qz3c6 Qz7d6.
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






Import Qz7d7 Qz7ae Qz339 Qz7ad Qz12c.




Import list.
Import Qz1d6 Qz1e2.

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
code s=guest_table ->Qz1d0.entry_call s(fresh_constructor_name k)args p ls sh ->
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
End Qz7d8.

Module Qz7d9.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1d0.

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
End Qz7d9.

Module Qz7da.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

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
read_only no_reads head = true -> Qz8e.framed slot_key head = true ->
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
(unfold has_word; rewrite (Qz8e.framed_sound _ _ Frame _ _ _ First Logic.I); exact Ptr).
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
read_only no_reads head = true -> Qz8e.framed (strlit "t") head = true ->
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

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.




Import Qz7d9 Qz7b1.
End Qz7da.

Module Qz7db.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf Qz1e Qzb Qz1d0 Qz1dd Qz30f Qz30a Qz5d6 Qz5d4 Qz5d7 Qz248 Qz5d1 Qz5d8 Qz7b4 Qz7b3 Qz7b5 Qz348 Qz34b Qz7ce Qz7cf Qz7ae Qz7d0 Qz7d1 Qz339 Qz7ad Qz7ca Qz15 Qz12c Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import string.
Import Ast.
Import Qz7b0 Qz5d5 Qz30c Qz9b Qz1e3.
Import Qz7d2 Qzd.
Definition table_set_entry_observer (p:prog 64) :=
match p with Dec key _ _ _ => bool_decide(key=strlit "klen") | _=>false end.
Example setter_floor_checked :
forallb(excluded_entry table_set_entry_observer Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz7db.

Module Qz7dc.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53e Qz53d.
Import Qz5c0.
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

Import Qz531.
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
End Qz7dc.

Module Qz7dd.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz540.
Import Qz5c0.
Import Qz7dc Qz53d.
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
End Qz7dd.

Module Qz7de.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Qz19a Qz578.
Import Qz579.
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
End Qz7de.

Module Qz7df.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Qz579 Qz19a.
Import Qz7de.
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
End Qz7df.

Module Qz7e0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Qz579 Qz19a.
Import Qz7de.
Import Parameters SourceSemantics.
Import Qz318 Qz551 Qz54c Qz58d Qz58e Qz545 Qz559 Qz591 Qz7df.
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
End Qz7e0.

Module Qz7e1.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e.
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
End Qz7e1.

Module Qz7e2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1bb Qz570 Qz515 Qz531 Qz53c.
Import Qz576.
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
End Qz7e2.

Module Qz7e3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Qz573 Qz575.
Import Qz3c6.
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
End Qz7e3.

Module Qz7e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Qz579 Qz19a.
Import Qz7de.
Import Parameters SourceSemantics.
Import Qz318 Qz551 Qz54c Qz58d Qz58e Qz545 Qz559 Qz7df.
Import Qz1bd Qz7e0 Qz576 Qz592 Qz595 Qz1c0 Qz537.
Import Qz7e1 Qz5be Qz5b4 Qz1b6.

Import Qz546 Qz1bb Qz591 Qz9c.
Import Qz19c Qz1ba.
Import Qz7e3 Qz7e2 Qz1b9 Qz5cb Qzb4.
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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz171.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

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
End Qz7e4.

Module Qz7e5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7e4 Qz3c6 Qz7d6 Qz7e3 Qzd Qzf Qz1b6 Qz1a0 Qz9b Qz96 Qz1ae Qz1b9 Qzb.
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
End Qz7e5.

Module Qz7e6.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz54f.
Import Qz7e4 Qz540 Qz5c0 Qz5c1 Qz5b4.
Import Qz7dc Qz7e5 Qz7d6 Qz3c6.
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
End Qz7e6.

Module Qz7e7.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz540.
Import Qz5c0.
Import Qz7dc Qz53d.
Import Qz7dd Qz7e6 Qz3c6 Qz7d6 Qz531.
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
End Qz7e7.

Module Qz7e8.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz515 Qz538.
Import Qz53c.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5b4 Qz1c0.
Import Qz1c3 Qz520 Qz5c0 Qz5c1 Qz594 Qz522 Qz541 Qz53d.
Import Qz7e7.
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
End Qz7e8.

Module Qz7e9.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.
Import Qz593 Qz1c3 Qz5b4 Qz5b5.
Import Qz5c3 Qz5c1 Qz5c0.
Import Qz7e7 Qz7e8 Qz7d6 Qz3c6 Qz7e6.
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
End Qz7e9.

Module Qz7ea.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz54f.
Import Qz7e4 Qz540 Qz5c0 Qz5c1 Qz5b4.
Import Qz53d Qz5a4 Qz512 Qz5c3 Qz55c.
Import Qz7e5 Qz7e7 Qz7d6 Qz3c6.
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



Import Qz520.
End Qz7ea.

Module Qz7eb.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.
Import Qz593 Qz1c3 Qz5b4 Qz5b5.
Import Qz5c3 Qz5c1 Qz5c0.
Import Qz7e7 Qz7e8 Qz7d6 Qz3c6 Qz7e6.
Import Qz7e9 Qz550 Qz7ea Qz5cb.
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
End Qz7eb.

Module Qz7ec.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3 Qz5a2 Qz592 Qz587 Qz591 Qz55a.
Import Qz5b4 Qz5b6.
Import Qz5c4 Qz5c0.
Import Qz7eb Qz7e9 Qz3c6 Qz7d6.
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
End Qz7ec.

Module Qz7ed.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qzb Qz191 Qz3c6 Qz593 Qz1c3 Qz195.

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
End Qz7ed.

Module Qz7ee.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5c5 Qz5c0 Qz5c3.
Import Qz7ec Qz7e9 Qz7e7 Qz7ed Qz5bd Qz3c6 Qz7d6.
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
End Qz7ee.

Module Qz7ef.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz524.
Import Qz51f Qz5c1 Qz5c0.
Import Qz7e9 Qz7e7 Qz7d6 Qz3c6.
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
End Qz7ef.

Module Qz7f0.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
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
End Qz7f0.

Module Qz7f1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz342 Qz7a8 Qz257 Qzc4 Qz202.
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
End Qz7f1.

Module Qz7f2.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz30f Qz248 Qz310 Qz7f1.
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
Import Qzb Qz1d6 Qza0.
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
End Qz7f2.

Module Qz7f3.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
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
End Qz7f3.

Module Qz7f4.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.

Import Qz5c9 Qz59a Qz5b6 Qz5b4 Qz5be.
Definition growing_set_result {F}(t:state 64 F) tab heap keys nodes order size stride cap pos next:=
ready_routed_table t tab keys nodes order size stride cap pos next \/exists ns ord,
ready_routed_table t tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\table_array_storage t tab (2*cap).
Import Qz5bd.
End Qz7f4.

Module Qz7f5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzed Qz382 Qz432 Qz383.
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
Import Qzb0 Qz2e9 Qz9b Qz1a0 Qzc1 Qz1e.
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
End Qz7f5.

Module Qz7f6.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.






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
End Qz7f6.

Module Qz7f7.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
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
End Qz7f7.

Module Qz7f8.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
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
End Qz7f8.

Module Qz7f9.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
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
End Qz7f9.

Module Qz7fa.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd Qzf Qz1d0 Qz1dd Qz8e Qz248.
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
End Qz7fa.

Module Qz7fb.
Import Base Classical.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz30f Qz248 Qz310 Qz7f1.
Local Abbreviation merge_body := (function_body guestFn_merge_tx_into_block).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz7fa Qz795 Qz7a8 Qzb.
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
End Qz7fb.

Module Qz7fc.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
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
End Qz7fc.

Module Qz7fd.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.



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
End Qz7fd.

Module Qz7fe.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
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
End Qz7fe.

Module Qz7ff.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qza0 Qz163 Qza1 Qza2 Qz1d0 Qzd Qzf.
Open Scope N_scope.
Import Qz1dd.
Import Qz7f7.
Import Ast.
Import Qz7f8 Qz248.
Import string.
Import Qz7f9 Qz7fb Qz7b2.
Import Qz7f2 Qz30f Qz310 Qz7fa Qzb.
Import Qz7fe Qz351 Qz34e Qz15.
Import Qz33f Qz340 Qz342 Qz2e4 Qz1db Qz1d5 Qz1e3.
Fixpoint scope_route (ds:list lexical_edge)(mark:prog 64->bool)(scope:prog 64):Prop:=
match ds with []=>True|_::rest=>let m:=path_mark rest mark in
excludes_site(disallowed_parent m(immediate_mark m))(fun _=>true)scope=true /\m scope=false /\
scope_route rest mark scope end.
Theorem recover_scoped_route {F} ds mark body goal scope (initial start last:state 64 F):
unique_route ds mark body goal ->scope_route ds mark scope ->code initial=guest_table ->
reached Qz15.entry_call initial scope start ->reached scope start goal last ->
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
End Qz7ff.
