From Candidate Require Import ProofBatch0076 ProofBatch0073 ProofBatch0051 ProofBatch0067 ProofBatch0049 ProofBatch0010 ProofBatch0002 ProofBatch0007 ProofBatch0024 ProofBatch0059 ProofBatch0000 ProofBatch0044 ProofBatch0004 ProofBatch0011 ProofBatch0001 ProofBatch0014 ProofBatch0052 ProofBatch0003 ProofBatch0027 ProofBatch0034 ProofBatch0039 ProofBatch0006 ProofBatch0021 ProofBatch0028 ProofBatch0050 ProofBatch0029 ProofBatch0025 ProofBatch0036 ProofBatch0008 ProofBatch0023 ProofBatch0022 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0032 ProofBatch0038 ProofBatch0041 ProofBatch0042 ProofBatch0040 ProofBatch0058 ProofBatch0045 ProofBatch0048 ProofBatch0043 ProofBatch0012 ProofBatch0053 ProofBatch0056 ProofBatch0071 ProofBatch0066 ProofBatch0054 ProofBatch0005 ProofBatch0033 ProofBatch0020 ProofBatch0046 ProofBatch0013 ProofBatch0035 ProofBatch0070 ProofBatch0030 ProofBatch0060 ProofBatch0063 ProofBatch0061 ProofBatch0065 ProofBatch0057 ProofBatch0055 ProofBatch0009 ProofBatch0075 ProofBatch0064 ProofBatch0062 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib Require ZArith.

Module Qz1900.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz18f5 Qz18f6 Qz1773 Qz18ff Qzc5b Qz144b Qzb5c Qzb5b Qz159 Qz4f Qze1 Qz31e Qz1010 Qz1011 Qz1 Qz1e Qz8ad Qz81 Qz3 Qz173 Qz5 Qz23 Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma mapped_three_args {A B}(f:A->option B) x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z);[intros _;eexists;reflexivity|discriminate]. Qed.

Definition execution_array_values {F}(start:state 64 F):=forall en site caller key root arr n mark,
reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
calls_here site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
has_word caller key arr ->has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
heap_ptr_at caller mark ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values caller arr mark n.

Definition execution_withdrawal_entry {F}(start:state 64 F):=forall en site caller args ls,
reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
Some args=List.nth_error execute_builder_args 2 ->execution_index_inputs start(set_locals ls(dec_clock caller)).

Theorem populated_execution_builder_inputs input ctxt s0 k en site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->
reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
(Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1) ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values En Path Here Enter Which.
destruct(initialized_execution_arrays input ctxt s0 k en site caller args D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & TxOrder & RcOrder & Bound & TxRoom & RcRoom & Fit & Hp).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code caller=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ Cs _ _ En) Path).
destruct(execution_descriptor_frontier rows caller site args top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Build:forall key root arr,((key=strlit "txs" /\root=strlit "txroot" /\arr=tx) \/(key=strlit "rcs" /\root=strlit "rroot" /\arr=rc)) ->
args=[Var Local key;Var Local(strlit "ntx");Var Local root] ->execution_index_inputs start(set_locals ls(dec_clock caller))).
{ intros key root arr Ch ->.
assert(Ar:has_word caller key arr)by(destruct Ch as[(-> & -> & ->)|(-> & -> & ->)];assumption).
assert(Order:start_key_before start arr)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];assumption).
assert(Room:w2n arr+16*n<=w2n mark)by(destruct Ch as[(_ & _ & ->)|(_ & _ & ->)];lia).
assert(V:indexed_descriptor_values caller arr mark n)by(eapply(Values en site caller key root arr n mark En Path);try eassumption;tauto).
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(mapped_three_args (eval caller) (Var Local key) (Var Local(strlit "ntx")) (Var Local root)
_ _ _ Ar N Args)as(out & A).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,arr,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold indexed_descriptor_call;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]]. }
destruct Which as[Which|Which];injection Which as ->.
- apply(Build (strlit "txs")(strlit "txroot")tx);[left;auto|reflexivity].
- apply(Build (strlit "rcs")(strlit "rroot")rc);[right;auto|reflexivity].
Qed.
Theorem execution_entries_from_descriptors input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->execution_withdrawal_entry start ->execution_index_entries start.
Proof.
intros D start Sites Values Withdraw en site caller args ls En Path Here Enter Which.
destruct Which as[<-|[<-|[<-|[]]]].
- apply(populated_execution_builder_inputs input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);left;reflexivity.
- apply(populated_execution_builder_inputs input ctxt s0 k en site caller _ ls D Sites Values En Path Here Enter);right;reflexivity.
- exact(Withdraw en site caller _ ls En Path Here Enter eq_refl).
Qed.
End Qz1900.

Module Qz1901.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzc5b Qzcb8 Qz1c2 Qze6 Qz144c Qz31e Qz1011 Qze7 Qz7 Qz8c Qz5 Qz1010 Qz81 Qz1 Qz144b.
Open Scope N_scope.
Import extra.
Import Qz144d Qz4f Qze1 Qz3 Qz67 Qz101e.

Import Qze7.
Lemma own_output_allocation_memory {F}(s caller:state 64 F)key actual tail site args:
code s=guest_table ->lreach(allocated_call key 32(Seq(build_indexed actual)tail))s site caller ->
calls_here site(strlit "build_mpt_indexed")args ->~In args(allcalls(strlit "build_mpt_indexed")tail) ->
memory caller=memory s.
Proof.
intros C Path Here Absent.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(body & ls & rt & val & z & Entry & Run & Shape & Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(entry_locals s _ _ _ _ _ _ _ _ _ C alloc_lookup_fields Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val C eq_refl Run)as(ptr & _ & _ & _ & -> & Mem & _)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(u & _ & Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(p & st & Edge & _)];[exact Mem|inversion Edge].
- pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_rect _ (Absent Bad)).
Qed.
Theorem transaction_output_allocation_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 0 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1 final_execution_builder_shapes)in Path.
eapply own_output_allocation_memory;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[Eq|[]]];discriminate Eq.
Qed.
Theorem receipt_output_allocation_memory {F}(s caller:state 64 F)site args:
code s=guest_table ->lreach receipt_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 1 ->memory caller=memory s.
Proof.
intros C Path Here Which;rewrite(proj1(proj2 final_execution_builder_shapes))in Path.
eapply own_output_allocation_memory;[exact C|exact Path|exact Here|].
injection Which as ->;cbn;intros[Eq|[]];discriminate Eq.
Qed.
End Qz1901.

Module Qz1902.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz144d Qz18e5 Qz18f0 Qz18f4 Qz1900 Qz1c2 Qz144b Qz1773 Qz378 Qz159 Qze1 Qz5 Qz3 Qz81 Qz1010 Qz31e Qz4f Qz1 Qz101e Qz1011 Qz1e Qz8ad Qz18 Qz450 Qz173 Qz23 Qz44f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1901 Qze7 Qz18e4.
Theorem first_two_output_frame input ctxt s0 k s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
(Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1) ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\start_key_before start a /\w2n a+8<=w2n hp) ->
(Some args=List.nth_error execute_builder_args 1 ->forall u ls,let actual:=[loc "txs";loc "ntx";loc "txroot"] in
lreach tx_root_allocation s(build_indexed actual)u ->
Qz81.entry_call u(strlit "build_mpt_indexed")actual(function_body guestFn_build_mpt_indexed)ls One ->
execution_index_inputs start(set_locals ls(dec_clock u))) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites At Trail Here [First|Second] H Cap Cells Inputs Held.
- rewrite(transaction_output_allocation_memory s caller site args (path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ At) Trail Here First);exact Held.
- pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
pose proof(proj1 final_execution_builder_shapes)as Shape;rewrite Shape in Trail.
destruct(execution_index_output_stage s caller "txroot" [loc "txs";loc "ntx";loc "txroot"] site args receipt_root_allocation hp frame C Trail Here
ltac:(injection Second as ->;cbn;intros[Eq|[]];discriminate Eq) H Cap Held)as(z & Step & Rest & Fz & _).
{ intros u z Visit Out Mark Room Limit Fu Run.
rewrite <-Shape in Visit;pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ Visit))as Call.
apply(execution_discard_builder_frame input ctxt s0 k u z (loc "txs")(loc "ntx")(strlit "txroot") hp (heap_next hp(n2w 32))frame D Sites Call).
- intros ls Enter;exact(Inputs Second u ls Visit Enter).
- exact Out.
- exact Mark.
- pose proof(w2n_lt(heap_next hp(n2w 32)));lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact Fu.
- exact Run. }
rewrite(receipt_output_allocation_memory z caller site args (lreach_code _ _ _ _ C Step) Rest Here Second);exact Fz.
Qed.
End Qz1902.

Module Qz1903.
Import Qz1010.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1443 Qz64f Qz64e Qze0 Qz81 Qz5 Qze1 Qz54 Qz378 Qz31e Qz144e Qzc5b Qzcb8 Qz144d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz144f Qz1c2.
Definition post_loop_writer (f:mlstring):=existsb(fun k=>bool_decide(f=k))(List.map strlit
["process_withdrawals";"process_general_purpose_requests";"build_block_access_list_rlp";"compute_state_root"]).
End Qz1903.

Module Qz1904.
Import Qz64.
Import Qze1.
Import Qze7.
Import extra.
Import Qz890.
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
Import Qzc5d Qzc5f Qz8ad Qz378 Qz3ab Qz4a Qz69 Qz4f Qz3b8.
Import Qzc64 Qzc65 Qzc6e Qzc6d Qz37c Qz376 Qz90 ProtectedGlobal Qz2b5 Qz42 Qz18.
Import Qz40 Qz1c2 Qzc Qz10 Qze3.
Import Qz1771 Qz11c Qz1773.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail (s t:state 64 F) vs body ls rt val z:
evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
Qz81.entry_call s f args body ls rt /\shape_of val=sh /\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,L in E.
destruct(clock s=?0) eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_ && _)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X & Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
End Qz1904.

Module Qz1905.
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
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz1c2 Qz1904 Qz18d9.
Theorem iteration_heap_floor {F}(s t:state 64 F) low:let p:=Qz1c2.tx_iteration in
code s=guest_table ->allocated_through low(globals s) ->
evaluate(p,s)=(None,t) ->allocated_through low(globals t).
Proof.
intros p C Init E.
assert(Marks:check_marks [] p=true)by reflexivity.
assert(Pure:writes_other_heap p=true)by reflexivity.
assert(No:excludes_site mem_init_mark after_memory_init p=true)by reflexivity.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Logic.I (N.le_0_l _) Init).
Qed.

Lemma trace_heap_floor {F}(s t:state 64 F)ds js low:
block_transactions s t ds js ->code s=guest_table ->allocated_through low(globals s) ->allocated_through low(globals t).
Proof.
intros Trace;induction Trace;intros C Floor;[exact Floor|].
apply IHTrace;[change(code u=guest_table);rewrite(evaluate_code_invariant _ _ _ _ H0);exact C|].
exact(iteration_heap_floor(dec_clock s)u low C Floor H0).
Qed.
End Qz1905.

Module Qz1906.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz18df Qz18dd Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Definition published_slots_survive {F}(rows en:state 64 F) tx rc :=
forall bo published,reached receipt_tail rows after_receipt_array published ->reached after_receipt_array published tx_body en ->
FLOOKUP(globals published)(strlit "bo")=Some(ValWord bo) ->
gas_cell published bo 24=Word tx ->gas_cell published bo 32=Word rc ->
gas_cell en bo 24=Word tx /\forall u,reached tx_body en receipt_encoding_binding u ->gas_cell u bo 32=Word rc.
Definition reached_encoder_room {F}(en:state 64 F)(mark:word 64):=
(forall u hp,reached tx_body en from_encoding u ->heap_ptr_at u hp ->w2n hp+17<=w2n mark) /\
(forall u hp,reached tx_body en receipt_encoding_binding u ->heap_ptr_at u hp ->w2n hp+9<=w2n mark).
Theorem process_layout_from_slot_frames input ctxt s0 k rows en caller site tx rc mark top n i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->lreach receipt_tail rows site caller ->
has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->i<n ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
w2n top<=w2n mark<=w2n heap_limit ->published_slots_survive rows en tx rc ->reached_encoder_room en mark ->
process_output_layout en tx rc mark i.
Proof.
intros D start Sites Rows Within Path Tx Rc I Gap End Top Cap Survive [TxRoom RcRoom].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Loc:forall k,In k[strlit "txs";strlit "rcs";strlit "ntx"] ->FLOOKUP(locals caller)k=FLOOKUP(locals rows)k).
{ intros k0 A;apply(lreach_lkeep k0 receipt_tail rows site caller);[|exact Path].
exact(proj1(forallb_forall _ _)ProofBatch0076.Qz18e3.receipt_tail_slots k0 A). }
unfold has_word in Tx,Rc;rewrite Loc in Tx,Rc by(cbn;auto).
destruct(descriptor_publication_before_processor input ctxt s0 k rows en tx rc D Sites Rows Tx Rc Within)
as(bo & pub & Edge & To & Bo & D24 & D32 & T24 & T32 & Front & Left).
destruct(initialized_processor_geometry input ctxt s0 k rows en top D Sites Rows Within Top ltac:(lia))
as((hp & fp & sp & P & O & High) & Geom).
specialize(Survive bo pub Edge To Bo T24 T32)as(T & R).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Rows Edge))as C.
assert(Globals:forall p z,reached after_receipt_array pub p z ->FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo)).
{ intros p z At;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers after_receipt_array=true)At));exact Bo. }
assert(Domain:forall p z,reached after_receipt_array pub p z ->memaddrs z=memaddrs pub).
{ intros p z At;pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rows Edge))as Mp.
rewrite(proj2(path_mapped _ _ _ _ Mp At));exact(eq_sym(proj2 Mp)). }
exists bo,hp,fp,sp;split;[exact P|split;[exact O|split;[exact(Globals _ _ To)|]]].
rewrite(Domain _ _ To);split;[exact D24|split;[exact T|split;[exact Left|]]].
split;[lia|split;[lia|split;[lia|split;[lia|split;[exact TxRoom|]]]]].
intros u Visit;destruct(Geom u Visit)as(h & H & B & Layout).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as A.
exists h,sponge_state_address,sponge_pad_address,sponge_frontier.
rewrite(Domain _ _ A);split;[exact H|split;[exact Layout|split;[exact(Globals _ _ A)|split;[exact D32|]]]].
split;[exact(R _ Visit)|split;[exact Front|split;[lia|split;[lia|exact(RcRoom _ _ Visit H)]]]].
Qed.
End Qz1906.

Module Qz1907.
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
Import Qz450 Qzd4 Qz1 Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz2ac Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz2e9 Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd22.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd58 Qz54.
Import Qz8f2.
Import Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.

Import Qzd5d Qzd59 Qzd57 Qzc0b Qze97 Qzc0c Qz8d4 Qz6a6 Qz8b7 Qzcc1 Qzcc3 Qzcc2 Qz6f8 Qz8ad Qz5d5 Qze9c Qzefe Qz670 Qzc06.
Import Qzd1f Qzcb0 Qzd20 Qzd21 Qzd23 Qz1653 Qz174e Qzcae Qzef Qz104d Qz1050 Qz13d2 Qzc5b Qzc5f Qz4a Qz378 Qz3ab Qzc5a Qz173 Qze1 Qze0 Qz8c Qz3b8 Qz4f9 Qz4fa Qzfc Qz67 Qz159.
Import Qz150.

Import Qz1906 Qz18dd Qz38a Qzc54 Qz31a Qz2f0 Qz44a.
Definition encoder_suffix (p:prog 64):=p=from_encoding \/ p=receipt_encoding_binding.
Theorem encoder_return_heap_floor {F}(s t:state 64 F)p hp ret:
encoder_suffix p ->code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n hp)(globals t).
Proof.
intros [->| ->] C H Cap Run;
lazymatch type of Run with evaluate(?q,_)=_=>refine(returning_marked_heap_floor q s t (w2n hp) ret C eq_refl eq_refl eq_refl _ Run)end.
all:exists hp;split;[exact H|lia].
Qed.
End Qz1907.

Module Qz1908.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem binding_spine_unique {F} p (s u v:state 64 F) goal:checked_binding_spine p=true ->code s=guest_table ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply caller_mark_unique;[exact(binding_spine_path p Q s u goal C A Mark)|exact(binding_spine_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Qz1908.

Module Qz1909.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz38a Qzbb3.
Definition transaction_encoding_mark(p:prog 64):=match p with DecCall k _ f _ (Seq(Store _ (RField 0(Var Local n))) _)=>bool_decide(k=strlit "enc") && bool_decide(f=strlit "encode_transaction") && bool_decide(n=strlit "enc")|_=>false end.
End Qz1909.

Module Qz190a.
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
Import Qz450 Qzd4 Qz1 Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz2ac Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz2e9 Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd22.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd58 Qz54.
Import Qz8f2.
Import Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.

Import Qzd5d Qzd59 Qzd57 Qzc0b Qze97 Qzc0c Qz8d4 Qz6a6 Qz8b7 Qzcc1 Qzcc3 Qzcc2 Qz6f8 Qz8ad Qz5d5 Qze9c Qzefe Qz670 Qzc06.
Import Qzd1f Qzcb0 Qzd20 Qzd21 Qzd23 Qz1653 Qz174e Qzcae Qzef Qz104d Qz1050 Qz13d2 Qzc5b Qzc5f Qz4a Qz378 Qz3ab Qzc5a Qz173 Qze1 Qze0 Qz8c Qz3b8 Qz4f9 Qz4fa Qzfc Qz67 Qz159.
Import Qz150.

Import Qz1906 Qz18dd Qz38a Qzc54 Qz31a Qz2f0 Qz44a.

Import Qz1907 Qz1908 Qzfe5 Qzde8 Qz4a6 Qz13ae Qz1909 Qz320.
Definition receipt_call_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rc") &&bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition encoder_mark(tx:bool):prog 64->bool:=if tx then transaction_encoding_mark else receipt_call_mark.
Definition encoder_site(tx:bool):=if tx then from_encoding else receipt_encoding_binding.
Example encoder_spines:forall tx,let mark:=encoder_mark tx in let site:=encoder_site tx in
forallb(excluded_entry mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine mark outside_transaction_entry tx_body=true /\mark site=true /\
prefix_target mark [] tx_body=Some site.
Proof. intros [];vm_compute;repeat split;reflexivity. Qed.
Theorem reached_encoder_exit {F}tx(s t u:state 64 F)ret:
code s=guest_table ->reached tx_body s (encoder_site tx) u ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists last,evaluate(encoder_site tx,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
intros C At Run;destruct(encoder_spines tx)as(Closed & Scan & Name & Route).
destruct(checked_prefix_path _ _ _ _ Route tx_body s s t ret (reached_root _ _) Run)as(enc & last & Way & Visit & Slots & Eval).
destruct(caller_path_exit_memory _ _ _ _ _ Way _ _ Eval)as(finish & Body & Mg);rewrite Run in Body;injection Body as <-.
pose proof(binding_spine_unique (encoder_mark tx)outside_transaction_entry Closed tx_body s u enc (encoder_site tx) Scan C Name At Visit)as ->.
exists last;exact(conj Eval(f_equal snd Mg)).
Qed.



Import Qz18e1.
Definition processor_return_room {F}(last:state 64 F)(mark:word 64):=
forall endp,heap_ptr_at last endp ->w2n endp<=w2n heap_limit ->w2n endp+17<=w2n mark.
Theorem encoder_room_from_return input ctxt s0 k rows en last top mark ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_tail rows ->
reached receipt_tail rows tx_body en ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->
evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->processor_return_room last mark ->reached_encoder_room en mark.
Proof.
intros D start Sites Rows En H Cap Run Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rows En))as Me.
destruct(initialized_processor_geometry input ctxt s0 k rows en top D Sites Rows En H Cap)as((hp & fp & sp & P & O & _) & Receipt).
assert(Bound:forall tx u next,reached tx_body en(encoder_site tx)u ->heap_ptr_at u next ->w2n next<=w2n heap_limit ->w2n next+17<=w2n mark).
{ intros tx u next Visit Heap Limit;destruct(reached_encoder_exit tx en last u ret (proj1 Me) Visit Run)as(z & Tail & Frame).
destruct(encoder_return_heap_floor u z (encoder_site tx)next ret ltac:(destruct tx;[left|right];reflexivity) (path_code _ _ (proj1 Me) _ _ Visit) Heap Limit Tail)
as(endp & Ptr & Grow & LimitEnd);rewrite <-Frame in Ptr;specialize(Room endp Ptr LimitEnd);lia. }
split;intros u next Visit Heap.
- destruct(transaction_encoding_frame en last ret Me Run)as(enc & Site & _ & _ & _ & Old).
destruct(encoder_spines true)as(Closed & Scan & Name & _).
pose proof(binding_spine_unique (encoder_mark true)outside_transaction_entry Closed tx_body en u enc from_encoding Scan (proj1 Me) Name Visit Site)as <-.
destruct(Old(n2w 0) hp fp sp P O ltac:(change(0+8<=w2n hp);destruct O as(Low & _);unfold sourceBase in Low;lia))as(h & Q & Ord & _).
pose proof(proj1 Q)as Same;rewrite Heap in Same;injection Same as <-.
exact(Bound true u next Visit Heap (proj1(proj2 Ord))).
- destruct(Receipt u Visit)as(h & P0 & (_ & Hi) & _);unfold heap_ptr_at in P0;rewrite Heap in P0;injection P0 as <-.
pose proof(Bound false u next Visit Heap Hi);lia.
Qed.
End Qz190a.

Module Qz190b.
Import Qz159.
Import Qz10 Qzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c2 Qz1c7 Qz26 Qz2 Qz1 Qzf Qz5 Qz3 Qz4f Qze7.
Open Scope N_scope.
Import Qz71f Qzc5a Qz81 Qzb5b.
Import Qz18d9 Qz1905 Qz190a Qz3ab Qze1 Qz1774 Qz383 Qze3 Qz173.
Theorem prefixes_with_return_room {F} root(start s t:state 64 F) ds js tx rc mark limit:
block_transactions s t ds js ->code start=guest_table ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,next) ->has_word head(strlit "i")(n2w i) ->
i<limit ->processor_return_room next mark ->output_descriptor_prefixes head tx rc mark i ->output_descriptor_prefixes next tx rc mark(i+1)) ->
forall i,i+N.of_nat(List.length ds)<=limit ->reached root start tx_loop s ->has_word s(strlit "i")(n2w i) ->
output_descriptor_prefixes s tx rc mark i ->output_descriptor_prefixes t tx rc mark(i+N.of_nat(List.length ds)).
Proof.
intros Trace C End Step;revert End;induction Trace;intros End i Cap At Ix P.
- now rewrite N.add_0_r.
- pose proof(proj2(loop_enters_children root start s u At H H0))as Next.
pose proof(nested_stride_sound (strlit "i") tx_iteration 1 eq_refl (dec_clock s)(n2w i) Ix)as Stride.
rewrite H0 in Stride;rewrite word_add_n2w in Stride.
cbn[List.length]in Cap;rewrite Nat2N.inj_succ in Cap.
assert(Room:processor_return_room u mark).
{ intros hp P0 Cap0.
assert(Floor:allocated_through (w2n hp)(globals u))by(exists hp;repeat split;auto;lia).
pose proof(End _ (trace_heap_floor _ _ _ _ _ Trace (path_code _ _ C _ _ Next) Floor));lia. }
specialize(IHTrace End (i+1) ltac:(lia) Next Stride (Step _ _ _ At H H0 Ix ltac:(lia) Room P)).
cbn[List.length];rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat(List.length decoded)))with(i+1+N.of_nat(List.length decoded))by lia;exact IHTrace.
Qed.
Theorem arrays_with_return_room {F} root(start s t:state 64 F) tx rc mark n:
code start=guest_table ->reached root start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head next i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
evaluate(tx_iteration,dec_clock head)=(None,next) ->has_word head(strlit "i")(n2w i) ->
i<n ->processor_return_room next mark ->output_descriptor_prefixes head tx rc mark i ->output_descriptor_prefixes next tx rc mark(i+1)) ->
output_descriptor_prefixes t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Step.
destruct(source_work_total statement_steps tx_loop s)as(k & Work).
destruct(tx_loop_run s t _ k (path_code _ _ C _ _ At) Run Work)as(_ & Full);destruct(Full eq_refl)as(ds & js & Trace & _).
assert(Count:N.of_nat(List.length ds)=n).
{ pose proof(trace_count_exact _ _ _ _ _ _ Trace Ix Num)as H.
change(signed_index(n2w 0))with 9223372036854775808 in H.
unfold signed_index in H;rewrite w2n_n2w in H.
change (dimword 64) with 18446744073709551616 in H;change(INT_MIN 64)with 9223372036854775808 in H.
rewrite (N.mod_small n) in H by lia;rewrite N.mod_small in H by lia;lia. }
pose proof(prefixes_with_return_room root start s t ds js tx rc mark n Trace C End Step 0 ltac:(lia) At Ix)as FullPrefix.
rewrite <-Count;apply FullPrefix;split;intros j J;lia.
Qed.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F) tx rc h i:
memory t=memory s ->output_descriptor_prefixes s tx rc h i ->output_descriptor_prefixes t tx rc h i.
Proof. unfold output_descriptor_prefixes,indexed_descriptor_values;intros E;rewrite E;trivial. Qed.
Theorem bounded_arrays_with_return_room {F} root(start s t:state 64 F) tx rc mark n:
code start=guest_table ->reached root start tx_loop s ->evaluate(tx_loop,s)=(None,t) ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "ntx")(n2w n) ->n<=2^32 ->(forall low,allocated_through low(globals t) ->low+32<=w2n mark) ->
(forall head d z v i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_decoder_body d ->
evaluate(tx_decoder_body,d)=(Some(panSem.Return v),z) ->output_descriptor_prefixes d tx rc mark i ->output_descriptor_prefixes z tx rc mark i) ->
(forall head en last ret i,reached root start tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->output_descriptor_prefixes en tx rc mark i ->output_descriptor_prefixes last tx rc mark(i+1)) ->
output_descriptor_prefixes t tx rc mark n.
Proof.
intros C At Run Ix Num Bound End Decode Process.
apply(arrays_with_return_room root start s t tx rc mark n C At Run Ix Num Bound End).
intros head next i Site Active Iter Index Small Room P.
destruct(descriptor_iteration_return_globals (dec_clock head) next i (path_code _ _ C _ _ Site) Index Iter)
as(d & z & en & last & val & ret & Rd & D & Md & Rp & Id & Me & Body & Mt & G).
assert(R:processor_return_room last mark)by(unfold processor_return_room,heap_ptr_at in *;rewrite <-G;exact Room).
pose proof(Decode head d z val i Site Active Index Small Rd D (descriptor_memory_equal head d _ _ _ _ Md P))as After.
exact(descriptor_memory_equal last next _ _ _ _ Mt
(Process head en last ret i Site Active Index Small Rp Id Body R (descriptor_memory_equal z en _ _ _ _ Me After))).
Qed.
End Qz190b.

Module Qz190c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz144d Qzc5b Qzcb8 Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz81 Qz159 Qz4f Qz5 Qz3ab.
Open Scope N_scope.

Import Qz144e Qze0 Qz1c2 Qz1010 Qz31e Qz18f6 Qz104d Qz67 Qz8c Qz4f9.
Import Qze1.
Local Definition output_builder (p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example outside_writers:forallb(excluded_entry output_builder writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example root_writers:forallb(excluded_entry(bind_key(strlit "txroot"))writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_after_loop_room {F}(last caller:state 64 F)site args mark low:
code last=guest_table ->allocated_through low(globals last) ->lreach tx_loop_tail last site caller ->
calls_here site(strlit "build_mpt_indexed")args ->heap_ptr_at caller mark ->low+32<=w2n mark.
Proof.
intros C Floor P Here Mark.
destruct(first_mark_run (bind_key(strlit "txroot"))(strlit "build_mpt_indexed")tx_loop_tail Qz144d.tx_root_allocation last caller site args eq_refl P Here)
as(mid & Pre & Path).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Pre))as Visit.
destruct(observed_output_floor (bind_key(strlit "txroot")) tx_loop_tail last mid Qz144d.tx_root_allocation low root_writers C eq_refl Floor Visit eq_refl)
as(hp & H & Bound & Cap).
pose proof(path_code _ _ C _ _ Visit)as Cm;rewrite(proj1 final_execution_builder_shapes)in Path.
destruct(execution_output_binding mid caller "txroot" 32 _ site args hp Cm H Cap Path Here)as(u & Enter & Rest & _ & _ & Heap & Grow & Hi).
pose proof(lreach_code _ _ _ _ Cm Enter)as Cu.
assert(Seen:output_builder site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
lazymatch type of Rest with lreach ?q _ _ _=>
destruct(observed_output_floor output_builder q u caller site (w2n(heap_next hp(n2w 32))) outside_writers Cu eq_refl ltac:(exists(heap_next hp(n2w 32));split;[exact Heap|lia]) (lreach_reached _ _ _ _ Rest) Seen)as(actual & A & Fit & _)end.
unfold heap_ptr_at in A;rewrite Mark in A;injection A as <-;change(w2n(n2w 32:word 64))with 32 in Grow;lia.
Qed.
End Qz190c.

Module Qz190d.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz17c Qz81 Qz5 Qz6ad Qz8ea Qz383 Qzae8.
Definition published_withdrawals_key:=strlit "wd_rlp_slices".
Local Definition after_publication f:=after_init_name f && negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:
forallb(entry_ok published_withdrawals_key after_publication)(functions guestAst)=true /\
keeps_key published_withdrawals_key after_publication withdrawal_builder_tail=true /\
keeps_key published_withdrawals_key after_publication (binding_continuation header_binding)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem execution_withdrawal_pointer {F}(header last resumed caller:state 64 F) r site:
code header=guest_table -> code resumed=guest_table ->
evaluate(withdrawal_builder_tail,header)=(r,last) ->
FLOOKUP(globals resumed)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key ->
reached(binding_continuation header_binding)resumed site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals header)published_withdrawals_key.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed & Tail & Cont).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(run_keeps_key _ _ Closed (_,header) C Tail _ _ Run).
Qed.
End Qz190d.

Module Qz190e.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qz876 Qzd3b Qz32a Qz8ea Qz5 Qz1e Qz1c6 Qz318 Qz190d Qzc61 Qz2ac Qz173 Qz8f5 Qz362 Qze1 Qz8f4 Qz44a.
Local Definition at_execute(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:
guest_sites header_bind_mark Qz1e.entry_call=[header_binding] /\
forallb(cut_entry header_bind_mark at_execute (fun _=>true))(functions guestAst)=true /\
before_cut header_bind_mark at_execute (fun _=>true) Qz1e.entry_call=true /\
before_cut header_bind_mark at_execute (fun _=>true) exec_call=false /\
forallb(excluded_entry at_execute outside_system)(functions guestAst)=true /\
excludes_site at_execute outside_system payload_header_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.





Import Qz320 Qzae5 Qzae8 Qzae6 Qz55.
Local Definition at_withdrawal_builder(p:prog 64):=match p with
|Seq(Call _ f (Var Global k::_)) _=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition header_children f:=header_trie_leaf f && negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:
forallb(excluded_entry at_withdrawal_builder header_children)(functions guestAst)=true /\
checked_spine at_withdrawal_builder header_children payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem execution_uses_published_pointer {F}(en rows caller h fin:state 64 F) ret site:
code en=guest_table ->reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->
FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path at_withdrawal_builder header_children Closed payload_header_body Spine en rows withdrawal_builder_tail C At eq_refl)as P.
destruct(evaluate(withdrawal_builder_tail,rows))as[result last]eqn:E.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(t & Whole & Same).
rewrite Run in Whole;injection Whole as <- <-.
unfold memory_globals in Same;injection Same as Mem G.
eapply (execution_withdrawal_pointer rows last (set_var(strlit "hdr")ret(set_locals(locals h)fin)) caller _ site);[exact(path_code _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|exact E| |exact Path].
change(FLOOKUP(globals fin)published_withdrawals_key=FLOOKUP(globals last)published_withdrawals_key);rewrite G;reflexivity.
Qed.
Import Qz6e3 Qz5f3 Qz8f.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q
|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None
|_=>None end.
Lemma returned_tail_sound {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & _).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qz8f.seq_return_after p1 p2 st fin ret (fun x y v E=>byte_flow_sound p1 Fall x y _ E) Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & _).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:
returned_tail at_withdrawal_builder payload_header_body=Some withdrawal_builder_tail.
Proof. vm_compute;reflexivity. Qed.



Import Qz1c2 Qz17c Qz18.
End Qz190e.

Module Qz190f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz190d Qz190e Qzae8 Qz18fa Qz18fe Qz144b Qz1c2 Qz18 Qz23 Qz450 Qze1 Qz81 Qz1e Qz1010 Qze0 Qzae5 Qz8ad Qz8f Qz1c6 Qz890 Qzaea Qz173 Qz362 Qze3 Qz3 Qz5 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qz8f3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma caller_spine_lexical {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End Qz190f.

Module Qz1910.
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

Import Qz8f6 Qz170.
Import Qz908 Qz8f9 Qze0 Qz957 Qz8fe Qz362 Qz2ac.
Import Qzae5 Qzae4 Qzae6.
Import Qzb01 Qzb18 Qz190e Qz600 Qz5bf Qz3ad Qzae8 Qz18fa Qz23 Qz1.
Local Definition at_withdrawal_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:
prefix_target at_withdrawal_count [strlit "wr"] withdrawal_root_body=Some after_header_trie /\
output_tail_floor_check withdrawal_root_body=true /\
forallb(excluded_entry at_withdrawal_count Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem header_withdrawal_array_apart {F}(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(strlit "wr")dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ withdrawal_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "wr") withdrawal_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct withdrawal_count_path as(WP & Flow & Obs).
destruct(checked_prefix _ _ _ _ WP withdrawal_root_body bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(strlit "wr")dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_withdrawal_count withdrawal_root_body bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct(header_withdrawal_builder_state post last next dst ret (path_mapped _ _ _ _ Mb Path) HpPost W E)
as(arr & top & count & u & end_ & Pub & Phase & Count & Arr & Nwd & Wr & _ & Fits & CapTop & _).
assert(U:u=rows).
{ destruct Qz190e.withdrawals_spine as(Cl & Sp).
apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in *;lia]].
Qed.
End Qz1910.

Module Qz1911.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import Qz5 Qz1 Qz8ad Qzd4.
Import Ast.
Import SourceSemantics.
Import Qzd35 Qzb5c Qz3 Qz81 Qz1e Qz5d5 Qzb1e Qz159 Qz8f3 Qz3ab Qz44f Qzb5b Qz82c Qzd2e Qz4a Qz1c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem builder_preserves_input_descriptors input ctxt s0 k s t hdr dst lower ret mark arr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
indexed_descriptor_call s mark arr n ->(0<n ->descriptor_order start hdr arr) ->
(0<n ->w2n sponge_frontier<=w2n arr) ->allocated_through(w2n hdr)(globals s) ->
sponge_block_table s hdr ->has_word s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->indexed_descriptor_values t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_ & _ & _ & _ & Room & Values).
destruct(Values j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j).
{ unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:descriptor_order start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(indexed_builder_keeps_separate_pair input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia) ltac:(lia)
(conj P (eq_ind_r (fun a=>memory s a=Word len) L Len)) Alloc Tab Out ltac:(lia) Fit Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qz1911.

Module Qz1912.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz190d Qz190e Qzae8 Qz18fa Qz18fe Qz144b Qz1c2 Qz18 Qz23 Qz450 Qze1 Qz81 Qz1e Qz1010 Qze0 Qzae5 Qz8ad Qz8f Qz1c6 Qz890 Qzaea Qz173 Qz362 Qze3 Qz3 Qz5 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qz8f3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz190f Qz1910 Qz1911 Qz1628 Qz18f9 Qz6f8 Qz320 Qzb5c Qz1011 Qz2ac Qz101e Qzd4 Qz23 Qz450 Qz1.
Theorem returning_header_withdrawal_values input ctxt s0 k en rows ret last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->evaluate(withdrawal_builder_tail,rows)=(Some(panSem.Return ret),last) ->
exists after hdr mark arr n,reached Qz1e.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) /\
reached Qz1e.entry_call start after_withdrawal_trie after /\heap_ptr_at rows mark /\ has_word rows(strlit "nwd")(n2w n) /\ w2n sponge_frontier<=w2n arr /\ n<=2^32 /\w2n arr+16*n<=w2n mark /\indexed_descriptor_values after arr mark n /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\w2n mark<=w2n heap_limit.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ En)as Ce.
destruct Qz190e.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.

destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Run)as(fin & Whole & Same).
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(header_withdrawal_array_apart en fin rows base ret (path_mapped _ _ _ _ M En) BaseEn Cap0 Whole Hit)
as(dst & array & Dest & Array & Dlow & Apart & End).
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in Run.
destruct(returning_sequence call _ rows last ret eq_refl Run)as(mid & Called & _).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:Qz81.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_inputs input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as(hdr & mark & arr & n & out & A & Hp & Bound & Room & Values & Order & Low & Cap & Table).

assert(ArgVals:arr=array /\out=ValWord dst /\ has_word rows(strlit "nwd")(n2w n)).
{ unfold withdrawal_args in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold has_word;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [-> Nwd]].
pose proof(reached_trans _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached Qz1e.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached Qz1e.entry_call start(function_body guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=function_body guestFn_build_mpt_indexed /\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_ && _)%bool;split;congruence. }
destruct B as[-> ->].
destruct(entry_locals rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_ & EqLs);subst ls.
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
assert(Front:w2n sponge_frontier<=w2n array)by(destruct Tab0 as(bs & tab & _ & _ & Bot & Gap & Fit & _);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold indexed_descriptor_values;cbn[set_locals memory].
eapply(builder_preserves_input_descriptors input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold indexed_descriptor_call;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt heap_limit);lia.
- exact Body.
- lia.
Qed.
End Qz1912.

Module Qz1913.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import list.
Import Qzb09 Qz159 Qz4d.
Import Qzaf5 Qzaf4 Qzafd Qzaf9 Qzafc Qz44f Qzd4 Qz1c5 Qz41 Qz7 Qz1c Qz4f.
Import Qzafe Qz82b Qz5f3 Qz42.
Import Qz8f3 Qz41a Qze0 ProtectedGlobal Qz2b5 Qz1c4 Qz8f.
Import Qzc4f Qzb0a Qz698 Qz378 Qz414 Qz416.
Theorem header_request_hash_memory {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->w2n sponge_frontier<=w2n base ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\forall a,above_sha_before hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_outside entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Fit Prefix Run)as(G & W).
exact(conj G W).
Qed.
Theorem header_final_keccak_memory {F}(s t:state 64 F) dst ret:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(locals s)(strlit "h")=Some ret /\forall a,w2n sponge_frontier<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M (St & Pad & As & Ap & Rs & Rp) Dst Fit E.
destruct(returning_sequence (discard "keccak256" header_keccak_args) _ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(header_load(strlit "pl")72)=Some(ValWord n)).
{ destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(header_load(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(header_load(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(scalar_load_word s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(word_keccak_call_frame s u (header_load(strlit "pl")64)(header_load(strlit "pl")72)(loc "bh") _ _ dst n (proj1 M) St Pad Dst Len As Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia) Fit Hash (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn[word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz1913.

Module Qz1914.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz8f3 Qz96d Qz96b Qz44f Qz676 Qz184 Qz8c Qz18 Qzef Qz7 Qz450 Qz389 Qzd4 Qz6a5 Qz23 Qz2ac Qz6a4.
Import SourceSemantics.
Import Qz414 Qz8fb Qz934 Qz907 Qz16a Qz389 Qz904 Qz1c4 Qz334 Qz76 Qz1c6 Qz4d Qz86.
Local Opaque guestAst guest_table evaluate.
Import Qz96f Qz9cd Qz9b9 Qz6e3 Qz9a6 Qz973.
Import Qz2ef Qz67 Qz9ce Qz906 Qz8f8 Qz51.
Import Qz9cf Qz9d0.
Import Qz415 Qz1c5 Qz3f9 Qz94 Qz890 Qz8f Qz4f6.
Import Qz9d1 Qz9d2.
Import Qz9d3 Qz968 Qz282 Qz9d4 Qz9d5 Qz9d6 Qz9d8.
Import Qz5d5 Qz7ab Qz173 Qz9d9 Qzae1 Qz9f7 Qz9b1 Qz954 Qz956 Qz159 Qz932 Qz197.
Import Qzae2 Qz908 Qzae3 Qzae6 Qz957 Qz630 Qz8f6 Qz8ea Qz362 Qz8f5.
Import Qzb15.
Import Qzaea Qzb19 Qz8b8.
Import Qzb1b Qzaf5.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qz1913 Qzb0a Qzc4f Qzc4c Qzc4d Qzafd Qzaf9 Qzafc Qz41a Qzb5b Qz82c Qzb5c Qz4a Qz8f Qz42.
Theorem withdrawal_header_suffix {F}(start s t:state 64 F) mark arr nwd rh bh ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_withdrawal_trie s ->
allocated_through(w2n mark)(globals s) ->w2n sponge_frontier<=w2n arr ->w2n arr+16*nwd<=w2n mark ->
has_word s(strlit "rh")rh ->has_word s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->
indexed_descriptor_values s arr mark nwd ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
indexed_descriptor_values t arr mark nwd.
Proof.
intros M0 Base At (base & Hp & Low & Limit) Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.

pose proof(reached_trans _ _ _ _ _ _ At Site)as Pub.
pose proof(request_hash_sha_globals start u M0 Base Pub)as SG.
pose proof(request_hash_keccak_layout start u M0 Base Pub)as Layout.
assert(R:has_word u(strlit "rh")rh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:has_word u(strlit "bh")bh)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(returning_sequence (discard "compute_requests_hash" header_request_args) header_final_keccak u fin ret eq_refl Tail)as(y & SHA & Kec).
destruct(header_request_hash_memory u y base top n rh mark (path_mapped _ _ _ _ M0 Pub) SG Hz (proj2 Range)
eq_refl R Bound Low (proj1 Range) ltac:(pose proof(w2n_lt arr);lia) Pref ltac:(lia) SHA)as(G & Wsha).
assert(By:has_word y(strlit "bh")bh)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ SHA);exact B).
assert(Ly:keccak_scratch_layout y sponge_state_address sponge_pad_address sponge_frontier)by(unfold keccak_scratch_layout;rewrite G;exact Layout).
destruct(header_final_keccak_memory y fin bh ret (mapped_preserved _ _ _ _ SHA (path_mapped _ _ _ _ M0 Pub))
Ly By ltac:(pose proof(w2n_lt arr);lia) Kec)as(_ & Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by (try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(indexed_descriptor_values fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr & len & P & L & Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia.
Qed.
End Qz1914.

Module Qz1915.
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

Import Qz8f6 Qz170.
Import Qz908 Qz8f9 Qze0 Qz957 Qz8fe Qz362 Qz2ac.
Import Qzae5 Qzae4 Qzae6.
Import Qzb01 Qzb18 Qz190e Qz600 Qz5bf Qz3ad Qzae8 Qz18fa Qz23 Qz1.
Import Qz1910 Qzc51 Qzc14 Qz101e Qz190f Qz1010.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:
prefix_target at_count [digest_key which] (digest_body which)=Some after_header_trie /\
output_tail_floor_check (digest_body which)=true /\
forallb(excluded_entry at_count Qz3ad.writer_family)(functions guestAst)=true /\
returned_tail Qz190e.at_withdrawal_builder after_header_trie=Some withdrawal_builder_tail /\
checked_spine Qz190e.at_withdrawal_builder Qz190e.header_children after_header_trie=true /\
keeps_local (digest_key which) after_header_trie && nobind (digest_key which) after_header_trie=true /\
keeps_local (strlit "wr") after_header_trie && nobind (strlit "wr") after_header_trie=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.

Theorem late_digest_before_withdrawals {F} which(s t rows:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
reached payload_header_body s withdrawal_builder_tail rows ->
exists dst arr,has_word rows(digest_key which)dst /\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst /\ w2n dst+32<=w2n arr /\ w2n arr<=w2n heap_limit.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which) as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ (digest_binding which) Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (digest_key which) (digest_body which) 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & Globals & Room & Limit & Tail).

destruct(digest_count_path which)as(WP & Flow & Obs & RP & Sp0 & Keep & KeepWr).
destruct(checked_prefix _ _ _ _ WP (digest_body which) bound bound fin ret (reached_root _ _) Tail)
as(post & last & Path & Slots & E).
assert(W:has_word post(digest_key which)dst)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=heap_next dst(n2w 32)).
assert(Hp:heap_ptr_at bound next)by(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(observed_output_floor at_count (digest_body which) bound post after_header_trie (w2n next) Obs (proj1 Mb) Flow
(ex_intro _ next (conj Hp(conj(N.le_refl _)Limit))) Path eq_refl)as HpPost.
destruct Qz190e.withdrawals_spine as(Cl & Sp).
assert(Unique:forall u,reached after_header_trie post withdrawal_builder_tail u ->u=rows).
{ intros u Pub;apply(spine_site_unique _ _ Cl payload_header_body s u rows withdrawal_builder_tail Sp (proj1 M) eq_refl);
[exact(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(returned_tail_sound _ _ _ RP _ post post last ret (reached_root _ _) E)as(again & fin2 & Pub & _).
pose proof(spine_caller_path _ _ Cl after_header_trie Sp0 post again withdrawal_builder_tail (proj1(path_mapped _ _ _ _ Mb Path)) Pub eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
pose proof(lreach_lkeep _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(lreach_lkeep _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(header_withdrawal_array_apart s t rows hdr ret M H Cap Run Hit)as(wd & arr & Wr & Arr & Dlow & Apart & End).
assert(Wpost:has_word post(strlit "wr")wd)by(unfold has_word in *;rewrite <-WrEq;exact Wr).
destruct(header_withdrawal_builder_state post last next wd ret (path_mapped _ _ _ _ Mb Path) HpPost Wpost E)
as(arr2 & top & count & u & end_ & Pub2 & _ & _ & Arr2 & _ & _ & _ & Fits & _).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as <-.
exists dst,arr;split;[unfold has_word;rewrite KeyEq;exact W|split;[exact Arr|unfold next in *;lia]].
Qed.
End Qz1915.

Module Qz1916.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz190d Qz190e Qzae8 Qz18fa Qz18fe Qz144b Qz1c2 Qz18 Qz23 Qz450 Qze1 Qz81 Qz1e Qz1010 Qze0 Qzae5 Qz8ad Qz8f Qz1c6 Qz890 Qzaea Qz173 Qz362 Qze3 Qz3 Qz5 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qz8f3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz190f Qz320 Qz2ac Qz101e Qz1011 Qzd4 Qz1 Qz3ab Qzd2a.
Definition published_count_at_return {F}(start en fin:state 64 F)(n:N):=
exists si pl (hdr:word 64),has_word en(strlit "si")si /\memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\w2n(pl+n2w 56)%w+8<=w2n hdr /\digit_workspace_before start(pl+n2w 56)%w /\
allocated_through(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
reached payload_header_body en withdrawal_builder_tail rows ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args,rows)=(None,after) ->
has_word rows(strlit "nwd")(n2w n) ->published_count_at_return start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ En)as Ce.
destruct Qz190e.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail Ce Hit eq_refl)as P.
pose proof(caller_spine_lexical _ _ _ _ _ P _ _ (lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args).
destruct(ordinary_call_exit _ _ _ _ _ Called Logic.I)as(vs & b & ls & sh & v & u & Args & Look & Body & _ & Mid).
assert(Cr:code rows=guest_table)by exact(path_code _ _ Ce _ _ Hit).
assert(Entry:Qz81.entry_call rows(strlit "build_mpt_indexed")withdrawal_args(function_body guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(returned_discard_has_clock _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_ && _)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex (l_seql call after_withdrawal_trie rows))as CallSite.
destruct(initialized_header_withdrawal_count input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity) Entry)
as[(si & pl & count & hdr & Si & Obj & Original & Nwd & _ & Front & Room & Digit & Kept) _].
unfold has_word in Num,Nwd;rewrite Num in Nwd;injection Nwd as <-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End Qz1916.

Module Qz1917.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz190d Qz190e Qzae8 Qz18fa Qz18fe Qz144b Qz1c2 Qz18 Qz23 Qz450 Qze1 Qz81 Qz1e Qz1010 Qze0 Qzae5 Qz8ad Qz8f Qz1c6 Qz890 Qzaea Qz173 Qz362 Qze3 Qz3 Qz5 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qz8f3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz190f Qz1910 Qz1911 Qz18f9 Qz6f8 Qz320 Qzb5c Qz1011 Qz2ac Qz101e Qzd4 Qz23 Qz450 Qz1.
Import Qz1912 Qz1914 Qz1915 Qzc51 Qz600 Qz3ad Qz3ac Qz3ab Qz7 Qzc54 Qz2db Qzc49 Qz6ad Qz17c Qz5bf Qz55 Qz318 Qz1628 Qz42.
Local Definition at_requests(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:
forallb(excluded_entry at_requests Qz3ad.writer_family)(functions guestAst)=true /\
output_tail_floor_check withdrawal_builder_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1916.
Theorem returned_header_count_and_descriptors input ctxt s0 k en fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists rows arr n hdr mark,reached payload_header_body en withdrawal_builder_tail rows /\
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
(0<n ->descriptor_order start hdr arr) /\sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals fin) /\(indexed_descriptor_values fin arr mark n /\ published_count_at_return start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(returned_tail_sound _ _ _ Qz190e.withdrawals_on_return _ en en fin ret (reached_root _ _) Run)
as(rows & last & Hit & E).
destruct(returning_header_withdrawal_values input ctxt s0 k en rows ret last D Sites En Hit E)
as(after & hdr & mark & arr & n & Rows & Addr & Called & After & Hp & Num & Front & Bound & Room & Values & Order & Table & Cap).
destruct Qz190e.withdrawals_spine as(Closed & Spine).
pose proof(spine_caller_path _ _ Closed _ Spine en rows withdrawal_builder_tail (proj1 Me) Hit eq_refl)as P.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E)as(z & Whole & Same);rewrite Run in Whole;injection Whole as <-.
unfold memory_globals in Same;injection Same as Mem G.
destruct(payload_header_binding_entry start en (proj1 M) En)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(base & si & pl & tx & count & Base & Cap0 & Tab0 & _).
assert(BaseEn:heap_ptr_at en base)by(rewrite Eq;exact Base).
destruct(late_digest_before_withdrawals true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh & arr1 & R & A1 & RhBase & Rlow & _).
destruct(late_digest_before_withdrawals false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh & arr2 & B & A2 & _ & Blow & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as <-;injection A2 as <-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")withdrawal_args)in *.
assert(FinHeap:allocated_through(w2n mark)(globals fin)).
{ rewrite G;eapply(returning_marked_heap_floor withdrawal_builder_tail rows last (w2n mark) ret (path_code _ _ (proj1 Me) _ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call after_withdrawal_trie,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached withdrawal_builder_tail rows after_withdrawal_trie after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs & Flow).
pose proof(observed_output_floor at_requests withdrawal_builder_tail rows after after_withdrawal_trie (w2n mark) Obs
(path_code _ _ (proj1 Me) _ _ Hit) Flow (ex_intro _ mark (conj Hp(conj(N.le_refl _)Cap))) Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(discard_call_locals _ _ _ _ Called).
assert(Rh:has_word after(strlit "rh")rh)by(unfold has_word;rewrite Local;exact R).
assert(Bh:has_word after(strlit "bh")bh)by(unfold has_word;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs & tab & B0 & _ & _ & Gap & Fit & _).
exists bs;split;[|lia].
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(matched_header_withdrawal_count input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold indexed_descriptor_values;rewrite Mem;exact(withdrawal_header_suffix start after last mark arr n rh bh ret M
(declaration_base _ _ _ D) After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End Qz1917.

Module Qz1918.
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
Local Definition exec_marker(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(excluded_entry exec_marker outside_system)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition execution_route_through(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),
code s=guest_table ->reached from s exec_call sys ->
exists t,follows_route ds from s target t /\reached target t exec_call sys.
Lemma execution_route_seq ds a b target:exec_marker(Seq a b)=false ->excludes_site exec_marker outside_system a=true ->
execution_route_through ds b target ->execution_route_through(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(q & t & Edge & Tail)].
{ assert(M:exec_marker exec_call=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(excluded_reach _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists; eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_bound ds key sh f args q target:outside_system f=true ->
execution_route_through ds q target ->execution_route_through(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(cmd & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(excluded_reach _ _ outside_constructor _ _ _ _ (child_code _ _ _ _ C Edge) No Tail);discriminate.
- destruct(Next F _ sys (child_code _ _ _ _ C Edge) Tail)as(last & Path & Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma execution_route_stop p:execution_route_through [] p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem execution_crosses_versioned:execution_route_through to_versioned block_hash_allocation vvh_site.
Proof. unfold to_versioned;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
Theorem execution_crosses_validation:execution_route_through vvh_to_header vvh_site validation_site.
Proof. unfold vvh_to_header;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]|apply execution_route_bound;[reflexivity|]]. Qed.
End Qz1918.

Module Qz1919.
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
Import Qz17c Qz6ad Qzc74 Qze3 ProtectedGlobal Qz44f Qzc75 Qzc76 Qzc77 Qz8f3 Qz5d5 Qz5d7 Qz31b Qzc7e.
Import Qz1918 Qz1c6.
Theorem execution_versioned_memory {F}(start s sys:state 64 F)(hdr:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start block_hash_allocation s ->
reached block_hash_allocation s exec_call sys ->
allocated_through(w2n hdr)(globals s) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock sys ->
exists t,reached Qz1e.entry_call start vvh_site t /\reached block_hash_allocation s vvh_site t /\reached vvh_site t exec_call sys /\
guest_arenas t /\allocated_through(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys (floor & Ptr & Low & Cap) Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(execution_crosses_versioned F s sys (proj1 Ms) Sys)as(t & Path & End).
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ Sys);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz2b5.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz2b5.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(reached_trans _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om].
- split.
+ exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+ exact(conj Si Keep).
Qed.
End Qz1919.

Module Qz191a.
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
Import Qz1918 Qzc75 Qz44a Qz1919 Qz1c6 Qz8f4.
Theorem execution_validation_memory {F}(start b sys:state 64 F)(hdr:word 64):
mapped start ->reached Qz1e.entry_call start vvh_site b ->reached vvh_site b exec_call sys ->
guest_arenas b ->allocated_through(w2n hdr)(globals b) ->
exists s,reached Qz1e.entry_call start validation_site s /\reached vvh_site b validation_site s /\reached validation_site s exec_call sys /\
guest_arenas s /\allocated_through(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys (hp & fp & sp & Ptr & Order) (floor & Hp & Low & High);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(execution_crosses_validation F b sys (proj1 Mb) Sys)as(s & Steps & End).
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
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import Qz6f8 Qz8ad Qz450 Qz18f9.

Import Qz5d5.
Theorem execution_constructor_to_validation_cut {F}(start resumed before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock before ->
reached Qz1e.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached Qz1e.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip block_hash_allocation)resumed exec_call before)in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(? & ? & Impossible & _)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
assert(S:reached Qz1e.entry_call start block_hash_allocation resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(execution_versioned_memory start resumed before floor lower M Base S Tail Heap Pr Sv Cut)
as(b & V & ToB & Next & A & H & _ & W).
destruct(execution_validation_memory start b before floor M V Next A H)
as(v & Valid & ToV & Path' & Av & Hv & _ & W').
assert(From:reached constructor_tail resumed block_hash_allocation resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(reached_trans _ _ _ _ _ _ From (reached_trans _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.

Theorem execution_constructor_to_validation {F}(start resumed before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start constructor_tail resumed ->reached constructor_tail resumed exec_call before ->
allocated_through(w2n floor)(globals resumed) ->
exists v,reached Qz1e.entry_call start validation_site v /\reached constructor_tail resumed validation_site v /\reached validation_site v exec_call before /\
guest_arenas v /\allocated_through(w2n floor)(globals v) /\
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_constructor_to_validation_cut start resumed before floor 0 M Base Prior Saved (N.le_0_l _) At Path Heap).
Qed.
End Qz191a.

Module Qz191b.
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
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qz63 Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz8f.
Import Qz1918 Qz191a Qz1c6 Qz8f4 Qzcaa Qzc49 Qz624.
Theorem execution_validated_memory_above_workspace input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start validation_site v ->reached validation_site v exec_call before ->
guest_arenas v ->allocated_through(w2n(floor:word 64))(globals v) ->
(exists ws,FLOOKUP(globals v)workspace_key=Some(ValWord ws) /\w2n ws+640<=low) ->
exists env,reached Qz1e.entry_call start environment_setup env /\reached environment_setup env exec_call before /\
allocated_through(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next (hp & fp & sp & P & O) (top & Hp & Low & High) (ws & W & Region).
rewrite(proj1 P)in Hp;injection Hp as <-.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start v M(declaration_base _ _ _ D) Visit)as Sc.
change(reached(Seq validation_call environment_setup)v exec_call before)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Qz1918.outside_constructor validation_call _ _ before (proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,v)=(None,_) |- _=>pose proof E as Normal;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in *.
assert(At:reached Qz1e.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
destruct(returning_validation_words en mid floor ws hp fp sp rv Ms P O Low Sc (validator_division_frame start en ws M At W) Body)as(H & Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.

Theorem execution_validated_memory input ctxt s0 k v before floor low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start validation_site v ->reached validation_site v exec_call before ->
guest_arenas v ->allocated_through(w2n(floor:word 64))(globals v) ->
(exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->
exists env,reached Qz1e.entry_call start environment_setup env /\reached environment_setup env exec_call before /\
allocated_through(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor (bs & B & Low).
destruct(initialized_validator_after_digits input ctxt s0 k v D Visit)as(bb & ws & Bs & W & Room).
rewrite B in Bs;injection Bs as <-.
eapply(execution_validated_memory_above_workspace input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qz191b.

Module Qz191c.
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
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz8f.
Import Qzcab Qzcac Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qz334 Qz87 Qz335.
Import Qz1918 Qz6ad Qz8f5 Qzc63 Qz1c6 Qzc77 Qz191a Qz6f8 Qz8ad Qz624.
Local Example outside_execute_call:forallb(excluded_entry Qz1918.exec_marker after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma execute_suffix_caller {F}(s t:state 64 F):
code s=guest_table ->reached execute_suffix s exec_call t ->s=t.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(_ & Eq)|(child & child_state & E & Rest)];[congruence|].
inversion E;subst.
match goal with A:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(excluded_reach _ _ outside_execute_call _ _ _ _ (child_code _ _ _ _ C E) No Rest)as Bad;discriminate Bad.
- pose proof(excluded_reach _ _ outside_execute_call exec_tail u exec_call t (child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma execution_environment_route:execution_route_through to_execute environment_setup execute_suffix.
Proof. unfold to_execute;repeat first[apply execution_route_stop|apply execution_route_seq;[reflexivity|vm_compute;reflexivity|]]. Qed.

Import Qz5d5.
Theorem execution_environment_preserves_cut {F}(start s before:state 64 F)(floor:word 64) lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock before ->
reached Qz1e.entry_call start environment_setup s ->reached environment_setup s exec_call before ->
allocated_through(w2n floor)(globals s) ->
allocated_through(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next (ptr & Ptr & Low & High).
pose proof(path_clock_bound _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M Base Prior Saved Site ltac:(lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(execution_environment_route _ s before (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
pose proof(execute_suffix_caller t before (path_code _ _ (proj1 Ms) _ _ At) Rest)as ->.
destruct execute_from_setup as(_ & U & Ch & _).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg).
split.
- rewrite <-(f_equal snd Mg:globals last=globals before);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
- intros a Bound;rewrite <-(f_equal fst Mg:memory last=memory before);apply(before_execute_words s last hp fp sp Ms P O Run);lia.
Qed.

Theorem execution_environment_preserves {F}(start s before:state 64 F)(floor:word 64):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start environment_setup s ->reached environment_setup s exec_call before ->
allocated_through(w2n floor)(globals s) ->
allocated_through(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(checked_pair_order start M Base(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exact(execution_environment_preserves_cut start s before floor 0 M Base Prior Saved (N.le_0_l _) Site Next H).
Qed.
End Qz191c.

Module Qz191d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import Qz1c6 Qz191a Qz191b Qz191c Qz18 Qz1e Qz81 Qz8ad Qz8ea Qz8f4 Qz44f Qz3ab Qz23 Qz450 Qze3 Qzd2a Qzd3e Qz625 Qz5 Qz3 Qzc49.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_payload_word_to_caller input ctxt s0 k resumed before (floor slot:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start constructor_tail resumed ->
reached constructor_tail resumed exec_call before ->digit_workspace_before start slot ->
w2n sponge_frontier<=w2n slot ->w2n slot+8<=w2n floor ->allocated_through(w2n floor)(globals resumed) ->
memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(execution_constructor_to_validation start resumed before floor M Base Sites At Path Heap)
as(v & Root & _ & Next & Arenas & Floor & Earlier).
destruct(reached_validator_workspace start v validation_site M Base (declared_workspace_zero _ _ D) eq_refl Root)as(ws & HpW & W).
destruct(execution_validated_memory_above_workspace input ctxt s0 k v before floor (w2n slot) D Root Next Arenas Floor (ex_intro _ ws (conj W (Digit ws HpW))))
as(env & E & Rest & Ae & Words).
destruct(execution_environment_preserves start env before floor M Base Sites E Rest Ae)as(_ & End).
rewrite(End slot Fit),(Words slot (N.le_refl _) Front Fit);apply Earlier;assumption.
Qed.
End Qz191d.

Module Qz191e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz318 Qz32a Qz1e Qz8ea Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b8 Qzd3b.
Import SourceSemantics.
Import Qzc46 Qz8ec Qz8f3 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qzb5c Qzc48 Qz23 Qzb9c.
Import Qz1628 Qzd2c Qzd29 Qz4a Qzd2e.
Import Qzd2a Qz927.
Lemma header_input_before_payload input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
w2n sponge_frontier<=w2n si /\ w2n si+96<=w2n pl /\digit_workspace_before start si /\
(forall x,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Site)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(_ & Mem & G & _ & _ & Loc).
unfold has_word in Si,Si0;rewrite Loc,Si0 in Si;injection Si as <-.
rewrite Mem,Obj0 in Obj;injection Obj as <-.
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)
as(si' & p' & fin' & bs & Digit & S & P & O & Bot & W & Top & (hp & Hp & Floor & Limit) & (rows & cnt & R & N & _ & Small) & _).
unfold has_word in S,P;rewrite Si0 in S;injection S as <-;rewrite Obj0 in O;injection O as <-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as <-;lia.
Qed.
Import Qzd3a Qz362 Qz3ab Qz18 Qz2ac Qz450 Qz173 Qz1628 Qz18f9 Qz1011 Qzc54 Qz8ad Qz6f8 Qz5d5 Qz8f Qz1.
Import extra.
Theorem returning_header_input_object input ctxt s0 k en fin ret si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start payload_header_body en ->
has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists (hdr:word 64),digit_workspace_before start si0 /\w2n sponge_frontier<=w2n si0 /\w2n si0+16<=w2n hdr /\
allocated_through(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ [ValWord si] (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_input_before_payload input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & Digit & Keys).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply returning_payload_header_floor;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values (conj Obj Other) Front ltac:(lia) (or_intror Keys) Prior Saved Run (N.le_0_l _))).
Qed.
Import Qz1910 Qzae8 Qz18fb Qz190d.
Theorem returned_count_before_array input ctxt s0 k en fin ret rows si0 pl0 arr0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->reached payload_header_body en withdrawal_builder_tail rows ->
FLOOKUP(globals rows)published_withdrawals_key=Some(ValWord arr0) ->
w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).
destruct(initialized_header_withdrawal_pair input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr & count & _ & _ & _ & Fit & _).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_withdrawal_array_apart _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst & a & _ & Published & Before & Apart & _).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as <-.
rewrite frame_slot_offset in Fit by(pose proof(w2n_lt hdr);lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End Qz191e.

Module Qz191f.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qz876 Qzd3b Qz32a Qz8ea Qz5 Qz1e Qz1c6 Qz318 Qz190d Qzc61 Qz2ac Qz173 Qz8f5 Qz362 Qze1 Qz8f4 Qz44a.
Import extra.
Import Qz190e Qz1011.
Theorem reached_returned_header_input {F}(start caller:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start exec_call caller ->
exists h en ret fin,reached Qz1e.entry_call start header_binding h /\
reached Qz1e.entry_call start payload_header_body en /\
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) /\
reached Qz1e.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))exec_call caller /\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct Qz190e.header_before_execute as(Unique & Closed & Good & Bad & Outside & Safe).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good Bad At)as(q & h & Mark & H & Path).
pose proof(reached_selected header_bind_mark _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h exec_call caller)in Path.
destruct(reach_first _ _ _ _ Path)as[(BadEq & _)|(q & b & Edge & Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
pose proof(excluded_reach _ _ Outside payload_header_body (set_locals ls(dec_clock h)) exec_call caller Ch Safe Tail)as No;discriminate No.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ch Fn L)as -> end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as <-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_ & ->);reflexivity.
Qed.
Import Qze7 Qz1 Qz1c2.
Lemma execute_input_local {F}(s block:state 64 F) si:
code s=guest_table ->child_run exec_call s block_body block ->has_word s(strlit "si")si ->has_word block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & Look & Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(entry_locals _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_ & ->);reflexivity.
Qed.
End Qz191f.

Module Qz1920.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc63 Qz1918 Qz4f9 Qz44a Qz1011 Qz191c Qz8f5 Qz81 Qze1 Qz318 Qz8ea Qz1c6 Qzc14 Qz42 Qz31e Qz8f4 Qz173 Qz5 Qz3 Qz1c2 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition input_to_execution(p:prog 64):=forall F(s caller:state 64 F),
code s=guest_table ->reached p s exec_call caller ->
FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma input_seq p q:excludes_site Qz1918.exec_marker outside_system p=true ->
keeps_local(strlit "si")p=true ->input_to_execution q ->input_to_execution(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(excluded_reach _ _ Qz1918.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);exact(keeps_local_sound _ (p,s) Frame _ _ W (or_introl eq_refl))end.
Qed.
Local Lemma input_binding key sh f args q:outside_system f=true ->key<>strlit "si" ->
input_to_execution q ->input_to_execution(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Qz1918.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(excluded_reach _ _ Qz1918.outside_constructor _ _ _ _ (child_code _ _ _ _ C E) No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->input_to_execution q ->input_to_execution(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & E & Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller (child_code _ _ _ _ C E) Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem execution_caller_input_slot:input_to_execution constructor_tail.
Proof.
assert(Stop:input_to_execution execute_suffix)by(intros F s caller C Path;rewrite(execute_suffix_caller s caller C Path);reflexivity).
repeat first[exact Stop|apply input_seq;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply input_binding;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End Qz1920.

Module Qz1921.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
Import Qzc61 Qz190e Qz1917 Qz1912 Qz1910 Qz1e Qz8ad Qzb1e Qzb5b Qz8f3 Qz3ab Qz44f Qz159 Qze1 Qz8ea Qz8f4 Qze3 Qz23 Qz450 Qz362 Qzae8 Qz190d Qz383 Qz18fa.
Import SourceSemantics.
Import Qz1916 Qz191d Qz191e Qz191f Qz1920.
Lemma reached_execute_edge {F}(start en:state 64 F):mapped start ->
reached Qz1e.entry_call start block_body en ->
exists u,reached Qz1e.entry_call start exec_call u /\child_run exec_call u block_body en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz1e.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz1e.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;exact(conj At Edge).
Qed.

Theorem execution_after_counted_withdrawal_header input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
reached block_body block site caller ->
exists resumed before rows arr n hdr mark,
reached Qz1e.entry_call start constructor_tail resumed /\ reached constructor_tail resumed exec_call before /\ reached exec_call before site caller /\
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\
reached Qz1e.entry_call start withdrawal_builder_tail rows /\(0<n ->descriptor_order start hdr arr) /\
sponge_block_table rows hdr /\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\allocated_through(w2n mark)(globals resumed) /\indexed_descriptor_values resumed arr mark n /\ child_run exec_call before block_body block /\
(exists en si pl,reached Qz1e.entry_call start payload_header_body en /\has_word en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\has_word block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(reached_execute_edge start block M At)as(before & A & Edge).
destruct(reached_returned_header_input start before (proj1 M) A)as(h & en & ret & fin & H & En & Whole & Resume & To & SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ To Edge) Inside)as Rest.
destruct(returned_header_count_and_descriptors input ctxt s0 k en fin ret D Sites En Whole)
as(rows & arr & n & hdr & mark & Hit & Addr & Num & Bound & Front & Room & Cap & Order & Table & Bs & Heap & Values & Payload).
assert(Ptr:FLOOKUP(globals caller)published_withdrawals_key=FLOOKUP(globals rows)published_withdrawals_key)
by(exact(execution_uses_published_pointer en rows caller h fin ret site (path_code _ _ (proj1 M) _ _ En) Hit Whole Rest)).
destruct Payload as(si & pl & initial & Si & Obj & Count & FrontCell & Fits & Digit & InitialFloor & FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before initial (pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(returning_header_input_object input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig & SiDigit & SiFront & SiFit & SiFloor & SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(execution_payload_word_to_caller input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia) SiFloor);exact SiValue. }
assert(SiBefore:has_word before(strlit "si")si).
{ unfold has_word in *;rewrite(execution_caller_input_slot _ resumed before (path_code _ _ (proj1 M) _ _ Resume) To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite <-SiCall;exact Si. }
pose proof(execute_input_local before block si (path_code _ _ (proj1 M) _ _ A) Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(returned_count_before_array input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(reached_trans _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End Qz1921.

Module Qz1922.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz4f Qz8c Qzd4 Qz159 Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz38a Qz173 Qz8f Qz4d Qz63 Qz385 Qzbb5 Qz69.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz31e Qz31f Qz318 Qz1c2 Qzc58 Qz327 Qze7.
Import Qz1c6 Qzc5f Qz3b8 Qzc5b.
Import Qzc61 Qz190e Qz1917 Qz1912 Qz1910 Qz1e Qz8ad Qzb1e Qzb5b Qz8f3 Qz3ab Qz44f Qz159 Qze1 Qz8ea Qz8f4 Qze3 Qz23 Qz450 Qz362 Qzae8 Qz190d Qz383 Qz18fa.
Import SourceSemantics.
Import Qz191a Qz191b Qz191c Qzc85 Qz88f Qz8d4 Qz4a Qz69.
Import Qz17c Qz8eb Qz82c Qz96c Qz876 Qz32b Qz6ad Qz32a Qz890 Qz96b Qz927.
Theorem execution_descriptor_memory_before input ctxt s0 k resumed before arr (mark:word 64) n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start constructor_tail resumed ->
reached constructor_tail resumed exec_call before ->w2n sponge_frontier<=w2n arr ->
w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->
allocated_through(w2n mark)(globals resumed) ->indexed_descriptor_values resumed arr mark n ->
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ allocated_through(w2n mark)(globals before) /\ indexed_descriptor_values before arr mark n.
Proof.
intros D start Sites At Path Front Room (bs & B & Low) Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(execution_constructor_to_validation start resumed before mark M Base Sites At Path Alloc)
as(v & V & From & Next & Arenas & Av & Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) constructor_tail resumed _ v (path_code _ _ (proj1 M) _ _ At) eq_refl From));exact B. }
destruct(execution_validated_memory input ctxt s0 k v before mark (w2n arr) D V Next Arenas Av (ex_intro _ bs (conj Bv Low)))
as(env & E & Rest & Ae & We).
destruct(execution_environment_preserves start env before mark M Base Sites E Rest Ae)as(A & W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad V)as(q & st & Q & R & T).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st _ v D R T)as(kk & bb & KR & BR & Order).
fold start in KR;rewrite K in KR;injection KR as <-;rewrite Bv in BR;injection BR as <-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr & len & P & L & R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply frame_slot_offset;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(tx_length_cell arr j)=w2n arr+(16*j+8))by(unfold tx_length_cell;apply frame_slot_offset;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import Qz1921.
Theorem execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
reached block_body block site caller ->
exists rows arr n hdr mark,
reached Qz1e.entry_call start withdrawal_builder_tail rows /\
FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
has_word rows(strlit "nwd")(n2w n) /\n<=2^32 /\w2n sponge_frontier<=w2n arr /\
w2n arr+16*n<=w2n mark /\w2n mark<=w2n heap_limit /\(0<n ->descriptor_order start hdr arr) /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ allocated_through(w2n mark)(globals block) /\indexed_descriptor_values block arr mark n /\
(exists en si pl,reached Qz1e.entry_call start payload_header_body en /\has_word en(strlit "si")si /\
memory en si=Word pl /\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\has_word block(strlit "si")si /\memory block si=Word pl /\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(execution_after_counted_withdrawal_header input ctxt s0 k block site caller D Sites At Path)
as(resumed & before & rows & arr & n & hdr & mark & A & To & _ & Ptr & Count & Bound & Front & Room & Cap & Hit & Order & _ & Bs & Alloc & Values & Edge & Source).
destruct(execution_descriptor_memory_before input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key & Heap & Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End Qz1922.

Module Qz1923.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3 Qzcb0 Qzcae Qzcaf Qz378 Qz3ab Qz18 Qz8c Qz81 Qze1 Qz1010 Qz1011 Qz74 Qz4a Qz159 Qz3 Qz5 Qz1 Qze3 Qz4f Qz173 Qz31e Qz101e Qz1446 Qz3ac ProtectedGlobal Qz50 Qz51 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition execution_factory_route(p:prog 64):=forall F(s caller:state 64 F) target args bo frame,
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
lreach p s target caller ->calls_here target(strlit "build_mpt_indexed")args ->
exists t,reached p s bal_initialization_site t /\lreach bal_initialization_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Lemma factory_route_store off val q:off<88 ->execution_factory_route q ->
execution_factory_route(Seq(Store(gas_addr(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & W & Right)]];[contradiction| |].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here)). }
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h & _ & Hi & _);apply frame_slot_offset;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(frame_below frame bo (memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(store_above s u (gas_addr(strlit "bo")off) val (bo+n2w off)%w (w2n bo) M (gas_address_eval s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below Keep Right Here)as(t & R & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.

Lemma factory_route_binding kind key sh args q:block_factory_name kind<>strlit "build_mpt_indexed" ->
execution_factory_route q ->execution_factory_route(DecCall key sh(block_factory_name kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(a & u & Edge & Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(lchild_child _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:Qz81.entry_call _ _ _ _ _ _ |- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(block_factory_frame kind _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor Fits Held Run)as(Floor' & Held').
pose proof(block_factory_globals kind _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
pose proof(mapped_preserved _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in * end.
destruct(Next F resume caller target xs bo frame Map (eq_trans B Bo) Floor' Below Held' Tail Here)as(t & R & Rest).
exists t;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.

Theorem execution_factories_preserve_frame:execution_factory_route output_tail.
Proof.
assert(Stop:execution_factory_route bal_initialization_site).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply factory_route_store;[vm_compute;reflexivity|]|apply(factory_route_binding BlockAllocate);[discriminate|]|apply(factory_route_binding BlockList);[discriminate|]].
Qed.
End Qz1923.

Module Qz1924.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3 Qzcb0 Qzcae Qzcaf Qz378 Qz3ab Qz18 Qz8c Qz81 Qze1 Qz1010 Qz1011 Qz74 Qz4a Qz159 Qz3 Qz5 Qz1 Qze3 Qz4f Qz173 Qz31e Qz101e Qz1446 Qz3ac ProtectedGlobal Qz50 Qz51 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz1923 Qz2ac Qz1c2 Qze3 Qz1e Qzc5f Qz5f7 Qz6f8 Qz8ad Qz5d5 Qzc5e Qzd44 Qzd43 Qz63 Qz8f Qz1c5 Qz4d Qz1c6 Qz450 Qz1019 Qz38a.
Import SourceSemantics Parameters.

Lemma execution_output_start {F}(en caller:state 64 F) target args:
lreach block_body en target caller ->calls_here target(strlit "build_mpt_indexed")args ->
exists s,reached block_body en output_init s /\lreach output_init s target caller /\
memory s=memory en /\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & t & E & Rest)];[contradiction|].
pose proof(lchild_child _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> & _)|(q & s & E2 & More)];[contradiction|].
pose proof(lchild_child _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.

Theorem execution_frame_to_balance_init {F}(start en caller:state 64 F) target args (mark:word 64) frame:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start block_body en -> lreach block_body en target caller ->
calls_here target(strlit "build_mpt_indexed")args ->
allocated_through(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->
exists t bo,reached block_body en bal_initialization_site t /\lreach bal_initialization_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(execution_output_start _ _ _ _ Path Here)as(s & Out & Rest & Mem & G).
pose proof(reached_trans _ _ _ _ _ _ At Out)as Begin.
destruct(checked_pair_order _ M Base (live_saved_pairs_sound _ (proj1 M) Sites))as(Stand & Pair).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin (N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Left|(a & Alloc & R1)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(u & Clear & R2)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct Floor as(h & H & Lo & Cap);rewrite <-G in H;rewrite(proj1 P)in H;injection H as <-.
destruct(initialized_output_prefix_frame s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_ & _ & Keep).
assert(Fu:holds frame(memory u))by(eapply(frame_below frame mark (memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(clearing_block_globals a u bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
assert(Au:allocated_through(w2n bo+88)(globals u))by(rewrite Gu;exists(heap_next bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(execution_factories_preserve_frame F u caller target args bo frame (mapped_preserved _ _ _ _ Clear Ma) ltac:(rewrite Gu;exact Bo) Au ltac:(intros x X;specialize(Below x X);lia) Fu R2 Here)as(t & R & T & B & Fl & Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply reached_trans;[exact Out|];eapply reached_trans;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End Qz1924.

Module Qz1925.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c3 Qzcb0 Qzcae Qzcaf Qz378 Qz3ab Qz18 Qz8c Qz81 Qze1 Qz1010 Qz1011 Qz74 Qz4a Qz159 Qz3 Qz5 Qz1 Qze3 Qz4f Qz173 Qz31e Qz101e Qz1446 Qz3ac ProtectedGlobal Qz50 Qz51 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qzcb8 Qzcb7 Qz63 Qz8f Qz17c Qz6a3 Qz2ac Qz1e Qz8ad Qz6f8 Qz5d5 Qzd4 Qz1c6 Qz38a.
Import SourceSemantics Parameters.
Theorem execution_balance_frame {F}(start s caller:state 64 F) target args bo frame:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start bal_initialization_site s ->lreach bal_initialization_site s target caller ->
calls_here target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
exists t,reached bal_initialization_site s beacon_call_site t /\lreach beacon_call_site t target caller /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(bal_site_arenas start s 0 M Base Prior Saved At (N.le_0_l _))as(hp & fp & sp & P & O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h & H & Low & High);rewrite(proj1 P)in H;injection H as <-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(u & Run & R1)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> & _)|[Left|(t & Skip & R2)]];[contradiction|exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Visit:reached bal_initialization_site s beacon_call_site u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(builder_initialization entry mid hp rv Ms (proj1 P)(proj1 O) High (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) Body)
as(buf & stop & Stop & _ & Lo & _ & Space & _ & _ & Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(run_keeps_key _ field_constructors _ (function_body guestFn_bal_init,entry) (proj1 Ms) _ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(frame_below frame bo (memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qz1925.

Module Qz1926.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz8c Qz101e Qz1c5 Qz362 Qz1019 Qzd4 Qze7 Qze3 Qze1.
Import lemmas.
Lemma builder_payload_local {F}(en caller:state 64 F)site args si pl:
has_word en(strlit "si")si ->memory en si=Word pl ->lreach block_body en site caller ->
calls_here site(strlit "build_mpt_indexed")args ->has_word caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & Read & Rest)];[contradiction|].
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X;rewrite Si in X;injection X as <-.
unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-.
unfold has_word;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(lreach_lkeep (strlit "pl") body st site caller eq_refl Rest)end;reflexivity.
Qed.

Definition execution_withdrawal_frame pl arr mark n:=
separating_conjunction (word_points_to(pl+n2w 56)%w (Word(n2w n))) (descriptor_prefix_assertion arr mark n).
Theorem counted_withdrawals_at_beacon input ctxt s0 k block site caller args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
exists t bo pl arr n mark,reached block_body block beacon_call_site t /\lreach beacon_call_site t site caller /\
has_word caller(strlit "pl")pl /\FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) /\
n<=2^32 /\w2n(pl+n2w 56)%w+8<=w2n arr /\w2n arr+16*n<=w2n mark /\ w2n mark<=w2n bo /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\
owned_below(execution_withdrawal_frame pl arr mark n)mark /\ holds(execution_withdrawal_frame pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller D Sites At (lreach_reached _ _ _ _ Path))
as(rows & arr & n & hdr & mark & Hit & Ptr & Count & Bound & Front & Room & Cap & Order & Key & Alloc & Values & en & si & pl & _ & _ & _ & _ & Cnt & Si & Obj & Fits).
pose proof(builder_payload_local block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
set(frame:=execution_withdrawal_frame pl arr mark n).
assert(Geometry:forall a,cells(descriptor_prefix_assertion arr mark n)a ->w2n arr<=w2n a /\w2n a+8<=w2n mark).
{ intros a(j & J & [->| ->]);unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(execution_frame_to_balance_init start block caller site args mark frame M (declaration_base _ _ _ D) Sites At Path Here Alloc Below Held)
as(mid & bo & Reach & Tail & Bo & Before & Fl & F).
destruct(execution_balance_frame start mid caller site args bo frame M (declaration_base _ _ _ D) Sites (reached_trans _ _ _ _ _ _ At Reach) Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia) F)as(t & Next & To & Bt & Ft & V).
exists t,bo,pl,arr,n,mark;split;[exact(reached_trans _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End Qz1926.

Module Qz1927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Local Definition at_index_call(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:
forallb(excluded_entry at_index_call writer_family)(functions guestAst)=true /\
output_tail_floor_check beacon_call_site=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma three_builder_arguments {A B}(f:A->option B) x y z a b vs:
f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->
exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End Qz1927.

Module Qz1928.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz144d Qz18e5 Qz18f0 Qz18f4 Qz1900 Qz1c2 Qz144b Qz1773 Qz378 Qz159 Qze1 Qz5 Qz3 Qz81 Qz1010 Qz31e Qz4f Qz1 Qz101e Qz1011 Qz1e Qz8ad Qz18 Qz450 Qz173 Qz23 Qz44f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem execution_final_builder_suffix input ctxt s0 k block s site caller args hp frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->execution_array_values start ->
reached Qz1e.entry_call start block_body block ->lreach block_body block tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\start_key_before start a /\w2n a+8<=w2n hp) ->
holds frame(memory s) ->holds frame(memory caller).
Proof.
intros D start Sites Values At Start Trail Here Which H0 Limit Cells Held.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(execution_two_roots_before_bloom block s caller site args hp frame C Start Trail Here Which H0 Limit Held)
as(b & top & AtB & R & Hb & Before & Cap & Fb).
{ intros u z key x y dst mark actual Earlier L Out Hp Low Fit Bound F0 Run.
pose proof(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ L))as Call.
eapply(execution_discard_builder_frame input ctxt s0 k u z x y (strlit key) dst mark frame D Sites Call).
- intros ls En;eapply(populated_execution_builder_inputs input ctxt s0 k block _ u _ ls D Sites Values At L);[split;reflexivity|exact En|exact Earlier].
- exact Out.
- exact Hp.
- pose proof(w2n_lt mark);lia.
- intros a Own;destruct(Cells a Own)as(Front & Key & Old);repeat first[assumption|split|left;lia|lia].
- exact F0.
- exact Run. }
eapply(bloom_allocation_to_withdrawal_builder start b caller site args top frame M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ At (lreach_reached _ _ _ _ AtB)) R Here Hb Cap);[|exact Fb].
intros a Own;destruct(Cells a Own)as(Front & _ & Old);split;[exact Front|lia].
Qed.
End Qz1928.

Module Qz1929.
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
Import Qz144b Qz144d Qz1c2.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_tx_output_owner {F}(start s caller:state 64 F)site args:
code start=guest_table ->reached Qz1e.entry_call start tx_root_allocation s ->
lreach tx_root_allocation s site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->
exists block,reached Qz1e.entry_call start block_body block /\lreach block_body block tx_root_allocation s.
Proof.
intros C Path Trail Here Which.
destruct(activation_split _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ (lexical_route_append _ _ _ _ _ _ Local Trail) Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1e.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ (lexical_route_append _ _ _ _ _ _ Local Trail) Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 ProofBatch0067.Qz144b.lists_checked) in M.
destruct ProofBatch0067.Qz144b.declarations as(B & S);destruct ProofBatch0067.Qz144b.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;injection Which as ->;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=block_body)by(unfold block_body;congruence);subst pc;eauto.
Qed.
End Qz1929.

Module Qz192a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc49 Qzc47 Qz96d Qzc4a Qz876 Qz6ad Qz877 Qze3 Qz81 Qze1 Qz31e Qz318 Qz32a Qz1e Qz8ea Qz42 Qz56 Qz55 Qz3 Qz5 Qz1 Qz1c5 Qz44a Qz2d2 Qzd4 Qze6 Qz8eb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3b8 Qzd3b.
Import SourceSemantics.
Import Qzc46 Qz8ec Qz8f3 Qz44f Qz159 Qz4f Qzb5b Qzb1e Qzb5c Qzc48 Qz23 Qzb9c.
Import Qzd2c Qzd29 Qz4a Qzd2e.
Import Qzd2a Qz927.
Import Qz18f9 Qz8ad Qz1011 Qz1c2.
Import Qz191e Qz1628 Qzd3a Qz8ea Qz18 Qz450 Qz173 Qz8f Qz1 Qz362 Qz1922 Qz1926 Qz1773 Qz1010.
Import extra.
Lemma payload_count_after_scratch input ctxt s0 k en si0 pl0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start payload_header_body en ->has_word en(strlit "si")si0 ->memory en si0=Word pl0 ->
w2n sponge_frontier<=w2n(pl0+n2w 56)%w /\ start_key_before start(pl0+n2w 56)%w.
Proof.
intros D start At Input Payload.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(payload_header_binding_entry start en (proj1 M) At)as(h & bindings & rt & To & Act & Eq).
destruct(initialized_header_binding_descriptors input ctxt s0 k h D To)
as(hdr & si & pl & tx & n & Ptr & Cap & Table & Si & Obj & Low & Room & _).

assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(entry_locals h _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ To) Fn Act A)as(_ & B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as <-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as <-.
destruct(header_input_before_payload input ctxt s0 k h si pl D To Si Obj)as(Front & Gap & _ & Keys).
assert(Cap64:w2n heap_limit+56<dimword 64)by(vm_compute;reflexivity).
unfold start_key_before;rewrite frame_slot_offset by lia;split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Theorem builder_count_after_scratch input ctxt s0 k block site caller args pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->has_word caller(strlit "pl")pl ->
w2n sponge_frontier<=w2n(pl+n2w 56)%w /\start_key_before start(pl+n2w 56)%w.
Proof.
intros D start Sites At Path Here Pl.
destruct(execution_counted_withdrawal_block_descriptors input ctxt s0 k block site caller D Sites At (lreach_reached _ _ _ _ Path))
as(rows & arr & n & hdr & mark & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & en & si & p & Header & Si & Obj & _ & _ & InSi & InObj & _).
pose proof(builder_payload_local block caller site args si p InSi InObj Path Here)as Pc.
unfold has_word in Pc;rewrite Pl in Pc;injection Pc as <-.
exact(payload_count_after_scratch input ctxt s0 k en si pl D Header Si Obj).
Qed.
Import Qz18d5 Qz378 Qzb5b Qz82c.
Lemma withdrawal_frame_cells_after_scratch {F}(start:state 64 F) pl arr mark n:
w2n sponge_frontier<=w2n(pl+n2w 56)%w ->start_key_before start(pl+n2w 56)%w ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->
forall a,cells(execution_withdrawal_frame pl arr mark n)a ->
w2n sponge_frontier<=w2n a /\ start_key_before start a /\w2n a+8<=w2n mark.
Proof.
intros Front Keys Gap Room a Cell.
assert(Order:w2n(pl+n2w 56)%w<=w2n a /\ w2n a+8<=w2n mark).
{ destruct Cell as[Eq|(j & J & [->| ->])].
- change(a=(pl+n2w 56)%w)in Eq;subst a;lia.
- rewrite (frame_slot_offset arr (16*j)) by(pose proof(w2n_lt mark);lia);lia.
- unfold tx_length_cell;rewrite (frame_slot_offset arr (16*j+8)) by(pose proof(w2n_lt mark);lia);lia. }
split;[lia|split;[intros key K;specialize(Keys key K);lia|lia]].
Qed.
End Qz192a.

Module Qz192b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Import Qz1926 Qz1927 Qz1773 Qzd4 Qz8c Qz1c5 Qz362 Qz378.
Local Lemma mapped_second {A B}(f:A->option B) x y z vs:
OPT_MMAP f[x;y;z]=Some vs ->exists value,f y=Some value.
Proof. cbn[OPT_MMAP];destruct(f x), (f y)eqn:Y;try discriminate;eauto. Qed.

Theorem execution_withdrawal_entry_from_counted_frame input ctxt s0 k block site caller args ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
Some args=List.nth_error execute_builder_args 2 ->
Qz81.entry_call caller(strlit "build_mpt_indexed")args(function_body guestFn_build_mpt_indexed)ls One ->
(forall t bo pl arr n mark,reached block_body block beacon_call_site t ->lreach beacon_call_site t site caller ->
has_word caller(strlit "pl")pl ->FLOOKUP(globals caller)published_withdrawals_key=Some(ValWord arr) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) ->allocated_through(w2n bo+88)(globals t) ->
w2n(pl+n2w 56)%w+8<=w2n arr ->w2n arr+16*n<=w2n mark ->w2n mark<=w2n bo ->owned_below(execution_withdrawal_frame pl arr mark n)mark ->
holds(execution_withdrawal_frame pl arr mark n)(memory t) ->holds(execution_withdrawal_frame pl arr mark n)(memory caller)) ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites At Path Here Which Enter Preserve.
destruct(counted_withdrawals_at_beacon input ctxt s0 k block site caller args D Sites At Path Here)
as(t & bo & pl & arr & n & mark & Reach & Tail & Pl & Ptr & Bound & Fits & Room & Gap & Order & Bo & Floor & Below & Held).
destruct(Preserve t bo pl arr n mark Reach Tail Pl Ptr Bo Floor Fits Room Gap Below Held)as(_ & CountWord & Values).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ct:code t=guest_table)by exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ At Reach)).
pose proof(lreach_reached _ _ _ _ Tail)as Rest.
assert(On:Qz1927.at_index_call site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct Qz1927.frontier_checks as[Outside Flow].
destruct(observed_output_floor _ beacon_call_site t caller site (w2n bo+88) Outside Ct Flow Floor Rest On)as(top & Hp & High).
change(Some args=Some[Var Global published_withdrawals_key;header_load(strlit "pl")56;Var Local(strlit "wroot")])in Which;injection Which as ->.
pose proof Enter as(vs & A & Look & Tick).
destruct(mapped_second _ _ _ _ _ A)as(value & Read).
destruct(scalar_load_word _ _ _ Read)as(w & ->).
destruct(local_field_pointer _ _ _ _ Read)as(x & X & W).
unfold has_word in X;rewrite Pl in X;injection X as <-.
change(memory caller(pl+n2w 56)%w=Word(n2w n))in CountWord;unfold gas_cell in W;rewrite CountWord in W;injection W as <-.
destruct(Qz1927.three_builder_arguments (eval caller) (Var Global published_withdrawals_key) (header_load(strlit "pl")56) (Var Local(strlit "wroot")) _ _ _ Ptr Read A)as(out & Args).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ (path_code _ _ Ct _ _ Rest) builder_decl Enter Args)as(_ & ->).
exists top,arr,n;split;[|split;[intros _;exact Order|lia]].
split;[exact Hp|split;[reflexivity|split;[reflexivity|split;[exact Bound|split;[lia|]]]]].
apply(descriptor_values_frame caller caller arr mark mark top n Values Room ltac:(lia));auto.
Qed.
End Qz192b.

Module Qz192c.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.

Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz378 Qz37e.
Import Qzc66 Qz376.
Theorem optional_access_old_word {F}(s t:state 64 F) tx hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->evaluate(optional_access,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as <-;exists hp;auto 8 using N.le_refl. }
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:Qz90.framed (set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:has_word bound(strlit "tx")tx)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M)as Mb.
destruct(access_binding_table bound last _ _ _ _ Mb Pm O Tb Fit Body)
as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Grow & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(installed_access_frame bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.
End Qz192c.

Module Qz192d.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.

Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz378 Qz37e.
Import Qzc66 Qz376.
Import Qz192c Qzc69 Qz42.
Lemma word_tag_or_skip {F}(s t:state 64 F) key (tag:word 64) body:
evaluate(If(Cmp asm.Equal(Var Local key)(Const tag))body Skip,s)=(None,t) ->
has_word s key tag \/t=s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body eval]in E.
destruct(FLOOKUP(locals s)key) as[[[w]| |]|]eqn:K;try discriminate E.
destruct(classical_dec(w=tag))as[->|Diff];[left;exact K|right].
cbn [ValWord asm.word_cmp]in E;destruct(bool_decide(w=tag))eqn:Eq in E;[apply bool_decide_spec in Eq;contradiction|].
change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
Lemma blob_or_authorization_frame {F}(s t:state 64 F) auth tx a hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate((if auth:bool then tagged_arm else blob_arm),s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,i<400 ->a<>(tx+n2w i)%w)by(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|assumption]).
destruct auth.
- destruct(word_tag_or_skip s t (strlit "t")(n2w 4)list_arm Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(authorizations_preserve_cell s t a tx M Tx Tag (Away 272 ltac:(lia))(Away 280 ltac:(lia)) Run hp fp sp P O ltac:(lia)).
- destruct(word_tag_or_skip s t (strlit "t")(n2w 3)(match blob_arm with If _ body _=>body|_=>Skip end) Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(blob_arm_preserves s t a tx M Tx Tag ltac:(intros;apply Away;lia) Run hp fp sp P O ltac:(lia)).
Qed.
Theorem decoder_suffix_old_word {F}(s t:state 64 F) tx hp fp sp a rv:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(returning_sequence optional_access after_access s t rv eq_refl Run)as(u & Acc & Rest).
destruct(optional_access_old_word s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1 & P1 & O1 & G1 & E1).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(mapped_preserved _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(returning_sequence blob_arm (Seq tagged_arm signature_fields) u t rv eq_refl Rest)as(v & Blob & R2).
destruct(blob_or_authorization_frame u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia) Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:has_word v(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(mapped_preserved _ u v _ Blob Mu)as Mv.
destruct(returning_sequence tagged_arm signature_fields v t rv eq_refl R2)as(z & Auth & Sign).
destruct(blob_or_authorization_frame v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia) Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:has_word z(strlit "tx")tx)by(unfold has_word;rewrite(Qz42.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(signature_record_outside z t tx rv a ltac:(intros;apply before_tx_offset;[pose proof(w2n_lt hp);lia|exact Low|lia]) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv)) Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End Qz192d.

Module Qz192e.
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

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qzc6c Qz192d Qz2e9.
Import alignment.
Lemma cut_transaction_region {F} mark target (u s:state 64 F) p tx hp fp sp a:
caller_path mark target u p s -> @tx_region_step F (before_mark mark p) ->mapped s ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s (strlit "tx") tx -> aligned 3 tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx ->memory u a=memory s a.
Proof.
intros Path Check M P O Tx Al Fit Low;destruct(before_mark_state _ _ _ _ _ Path)as(z & Run & Same).
rewrite <-(f_equal fst Same:memory z=memory u);exact(proj2(Check _ _ _ _ _ _ M P O Tx Al Fit Run) a Low).
Qed.
Example decoder_before_alloc_check:read_only no_reads(before_mark(binding_name "tx")rlp_decoder)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_decoder_old_word {F}(s t:state 64 F) base frame scratch cell rv:
mapped s ->arena_pointers s base frame scratch ->ordered_arenas base frame scratch ->
w2n cell+8<=w2n base ->evaluate(rlp_decoder,s)=(Some(panSem.Return rv),t) ->memory t cell=memory s cell.
Proof.
intros M Pin Oin Low E;assert(Arenas:guest_arenas s) by (exists base,frame,scratch;auto);destruct decoder_prefix_checks as (First & Second & Third & Heap2 & Heap3).
destruct(checked_prefix_path _ _ _ _ tx_alloc_path _ _ _ _ _ (reached_root _ s) E) as (a & z & Path1 & R1 & _ & Bind1).
destruct(caller_path_exit_memory _ _ _ _ _ Path1 _ _ Bind1) as (end1 & End1 & Mem1);rewrite E in End1;injection End1 as <-.
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path1 First M Arenas) as (tx & fp & sp & P & O).
assert(Ma:mapped a) by (split;[rewrite(reached_code _ _ _ _ R1);apply M|rewrite(reached_domain _ _ _ _ R1);apply M]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R1 Bind1) as (vs & pc & ls & rt & v & allocated & z1 & Args & L & _ & Alloc & R2 & Tail).
cbn [OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ma) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock a) allocated tx fp sp v (proj1 Ma) P O L Alloc) as (-> & Room & P1 & O1 & CleanAlloc).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(M1:mapped first) by exact(mapped_preserved _ (set_locals ls(dec_clock a)) _ _ Alloc Ma).
assert(T1:has_word first(strlit "tx")tx) by (unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail) as (b & z2 & Path2 & Rb & Slots & Bind2).
assert(Mb:mapped b) by (split;[rewrite(reached_code _ _ _ _ Rb);apply M|rewrite(reached_domain _ _ _ _ Rb);apply M]).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path2 Second M1 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P1 O1))))) as (h & f & sp' & Pb & Ob).
pose proof(prefix_heap_slot _ _ _ _ _ Path2 (proj1 M1) Heap2) as H1.
assert(Hh:h=heap_next tx(n2w 400)).
{ pose proof(proj1 Pb) as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h)) in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h)) in H;rewrite(proj1 P1) in H;injection H;auto. }
assert(Tb:has_word b(strlit "tx")tx) by (unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact T1).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Rb Bind2) as (args & fn & params & sh & out & mid & z3 & SliceArgs & Look & _ & Slices & R3 & Body).
assert(Fn:FLOOKUP guest_table slices_name=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(bounded_slices_frame (set_locals params(dec_clock b)) mid h f sp' out Mb Pb Ob Slices) as (n & -> & _ & SliceRoom & P2 & O2 & CleanSlice & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st) in * end.
assert(M2:mapped second) by exact(mapped_preserved _ (set_locals params(dec_clock b)) _ _ Slices Mb).
destruct(checked_prefix_path _ _ _ _ after_slices_path _ _ _ _ _ R3 Body) as (pre & last & Path3 & R & Slots3 & End).
destruct(caller_path_arenas _ _ _ _ _ _ (@decoder_arenas_sound F) Path3 Third M2 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj P2 O2))))) as (hp & ff & ss & P3 & O3).
pose proof(prefix_heap_slot _ _ _ _ _ Path3 (proj1 M2) Heap3) as H2.
assert(Hp:hp=heap_next h(n2w(w2n n*16))) by (pose proof(proj1 P3) as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp)) in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp)) in H;rewrite(proj1 P2) in H;injection H;auto).
assert(Tp:has_word pre(strlit "tx")tx) by (unfold has_word;rewrite(Slots3 _ (or_introl eq_refl));unfold second;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre) by (split;[rewrite(reached_code _ _ _ _ R);apply M|rewrite(reached_domain _ _ _ _ R);apply M]).
destruct(returning_sequence optional_access after_access pre last rv eq_refl End) as (post & Arm & Rest).
assert(Before:w2n tx+400<=w2n hp) by (change(w2n(n2w 400:word 64)) with 400 in Room;subst h hp;lia).
destruct(caller_path_exit_memory _ _ _ _ _ Path2 _ _ Bind2) as (e2 & E2 & MG2);rewrite Tail in E2;injection E2 as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path3 _ _ End) as (e3 & E3 & MG3);rewrite Body in E3;injection E3 as <-.
(* Recover the exit frames of the two successful declaration calls. *)
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind1) as (vs' & pc' & ls' & rt' & v' & mid' & z' & A' & L' & Call' & Tail' & ->).
cbn [OPT_MMAP eval] in A';injection A' as <-;rewrite(proj1 Ma),L in L';injection L' as <- <- <-;rewrite Alloc in Call';injection Call' as <- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind2) as (args' & fn' & params' & sh' & out' & mid' & z' & A' & L' & Call' & End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args) by congruence end;subst args'.
assert(FnEq:fn'=function_body guestFn_rlp_list_to_slices) by congruence;assert(ParamEq:params'=params) by congruence;subst fn' params';rewrite Slices in Call';injection Call' as <- <-;fold second in End';rewrite Body in End';injection End' as <-.
destruct(before_mark_state _ _ _ _ _ Path1)as(zero & Run0 & Same0).
pose proof(read_only_sound _ (@no_reads_sound F) _ decoder_before_alloc_check _ _ _ (proj1 M) Run0)as SameStart.
pose proof(eq_trans(eq_sym Same0)SameStart)as PreAlloc.
assert(Base:tx=base)by(pose proof(proj1 P)as H;rewrite(f_equal snd PreAlloc:globals a=globals s)in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;pose proof(proj1 Pin)as J;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in J;rewrite J in H;injection H;auto).
assert(LowTx:w2n cell+8<=w2n tx)by(now rewrite Base).
assert(Al:aligned 3 tx)by(unfold ordered_arenas in O;tauto).
assert(Bound:w2n tx+400<=w2n h)by(change(w2n(n2w 400:word 64)) with 400 in Room;rewrite Hh;exact Room).
assert(T2:has_word second(strlit "tx")tx)by(unfold second,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
change(w2n(n2w 400:word 64)) with 400 in Room.
pose proof(cut_transaction_region _ _ _ _ _ _ _ _ _ cell Path2 (@checked_transaction_header F) M1 P1 O1 T1 Al Room LowTx)as Header.
pose proof(cut_transaction_region _ _ _ _ _ _ _ _ _ cell Path3 (@checked_transaction_fields F) M2 P2 O2 T2 Al ltac:(eapply N.le_trans;[exact Bound|];eapply N.le_trans;[|exact SliceRoom];lia) LowTx)as Fields.
pose proof(decoder_suffix_old_word _ _ _ _ _ _ cell _ Mp Tp P3 O3 Before LowTx End)as Suffix.
rewrite(f_equal fst (eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last),Suffix,Fields.
change(memory mid cell=memory s cell).
rewrite(proj2(proj2 CleanSlice) cell ltac:(lia));change(memory b cell=memory s cell);rewrite Header.
change(memory allocated cell=memory s cell);rewrite CleanAlloc;exact(f_equal(fun g=>fst g cell)PreAlloc).
Qed.
Theorem transaction_decoder_old_word {F}(s t:state 64 F) hp fp sp a rv:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n a+8<=w2n hp ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M P O Low Run.
destruct(transaction_decoder_call_frame s t rv M Run)as(en & last & Body & Me & Enter & Exit).
assert(Pe:arena_pointers en hp fp sp)by(unfold arena_pointers;rewrite(f_equal snd Enter:globals en=globals s);exact P).
rewrite(f_equal fst Exit:memory t=memory last),(returning_decoder_old_word en last hp fp sp a rv Me Pe O Low Body).
exact(f_equal(fun g=>fst g a)Enter).
Qed.
End Qz192e.

Module Qz192f.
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
Import Qz192e Qz383.
Local Definition tx_decode_body_mark(p:prog 64):=match p with
|Dec tx _ (Const _) (Dec rc _ (Const _) _)=>bool_decide(tx=strlit "tx" /\rc=strlit "rc")
|_=>false end.
Local Example tx_decode_exclusions:
forallb(excluded_entry tx_decode_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry tx_decode_body_mark init_only)(functions guestAst)=true /\
forallb(excluded_entry tx_decode_body_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_decode_transaction_frame input ctxt s0 k root b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
output_tail_floor_check root=true ->checked_live_saved_pairs start ->reached Qz1e.entry_call start root b ->
allocated_through low(globals b) ->reached root b(function_body guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start Tracks Sites At Floor Site Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(checked_pair_order _ M Base(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct tx_decode_exclusions as(A & I & W).
assert(Arenas:guest_arenas s).
{ refine(paired_source_arena tx_decode_body_mark start s (function_body guestFn_decode_transaction) 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(hp & fp & sp & Ptr & O).
destruct(observed_output_floor tx_decode_body_mark root b s (function_body guestFn_decode_transaction) low W C
Tracks Floor Site eq_refl)as(mark & Hp & Bound).
pose proof(proj1 Ptr)as H;change(heap_ptr_at s hp)in H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
apply(holds_local frame (memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
exact(transaction_decoder_old_word s t mark fp sp a ret (path_mapped _ _ _ _ M R) Ptr O ltac:(lia) Run).
Qed.
Theorem beacon_decode_transaction_frame input ctxt s0 k b s t low frame ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start beacon_call_site b ->
allocated_through low(globals b) ->reached beacon_call_site b(function_body guestFn_decode_transaction)s ->
(forall a,cells frame a ->w2n a+8<=low) ->holds frame(memory s) ->
evaluate(function_body guestFn_decode_transaction,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros D start;exact(reached_decode_transaction_frame input ctxt s0 k beacon_call_site b s t low frame ret D ProofBatch0067.Qz1450.beacon_tracks_floor).
Qed.
End Qz192f.

Module Qz1930.
Import Qz10 Qzc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz1c2 Qz1c7 Qz26 Qz2 Qz1 Qzf Qz5 Qz3 Qz4f Qze7.
Open Scope N_scope.
Import Qz71f Qzc5a Qz81 Qzb5b.
Import Qz18d9 Qz1904 Qz383 Qze1 Qze3 Qz173.
Local Lemma descriptor_memory_equal {F}(s t:state 64 F) tx rc h i:
memory t=memory s ->output_descriptor_prefixes s tx rc h i ->output_descriptor_prefixes t tx rc h i.
Proof. unfold output_descriptor_prefixes,indexed_descriptor_values;intros E;rewrite E;trivial. Qed.
End Qz1930.

Module Qz1931.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Import Qz1926 Qz1927 Qz1773 Qzd4 Qz8c Qz1c5 Qz362 Qz378.
Import Qz1928 Qz1929 Qz192a Qz144e Qze0 Qzc5b Qz144d Qz1450 Qz192b Qz1900 Qz18ff.
Import Qz192f Qz104d Qz18d9 Qz1930 Qz383 Qz71f Qz10 Qzc Qzf.
Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Lemma descriptor_cells_before_top arr mark (top:word 64) i:
w2n arr+16*i<=w2n top ->owned_below(descriptor_prefix_assertion arr mark i)top.
Proof.
intros Fit a(j & J & [->| ->]).
- rewrite(frame_slot_offset arr (16*j))by(pose proof(w2n_lt top);lia);lia.
- unfold tx_length_cell;rewrite(frame_slot_offset arr (16*j+8))by(pose proof(w2n_lt top);lia);lia.
Qed.
Theorem decoder_keeps_output_prefixes input ctxt s0 k rows d z tx rc mark top i val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start receipt_tail rows ->
heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows tx_decoder_body d ->
w2n tx+16*i<=w2n top ->w2n rc+16*i<=w2n top ->
evaluate(tx_decoder_body,d)=(Some(panSem.Return val),z) ->output_descriptor_prefixes d tx rc mark i ->
output_descriptor_prefixes z tx rc mark i.
Proof.
intros D start Sites At Hp Cap Site Tx Rc Run [A B].
assert(Floor:allocated_through(w2n top)(globals rows))by(exists top;split;[exact Hp|lia]).
assert(Keep:forall arr,w2n arr+16*i<=w2n top ->indexed_descriptor_values d arr mark i ->indexed_descriptor_values z arr mark i).
{ intros arr Room Before;apply(reached_decode_transaction_frame input ctxt s0 k receipt_tail rows d z (w2n top)(descriptor_prefix_assertion arr mark i) val D
ltac:(pose proof receipt_array_cuts;tauto) Sites At Floor Site (descriptor_cells_before_top arr mark top i Room) Before Run). }
split;[exact(Keep tx Tx A)|exact(Keep rc Rc B)].
Qed.
End Qz1931.

Module Qz1932.
Import Qz190b Qz190c.
Import Qz190a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1922 Qz1924 Qz1925 Qzcb8 Qz18d5 Qz378 Qzb1e Qz159 Qz4a Qz82c Qzb5b Qzcb0 Qz190d Qzae8 Qz44f Qz927 Qze3 Qz81 Qz31e Qz1010 Qz1c2 Qz8ad Qz18 Qz1e Qz3ab Qz23 Qz450 Qz173 Qz1 Qz4f Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import extra.
Import Qz600 Qz3ad Qz3ac Qz5bf Qz318 Qz1c4 Qz144b Qzb5c Qzaff Qze1 Qze3 Qz1011 Qzf7 Qz3 Qz450 Qz173.
Import Qz1926 Qz1927 Qz1773 Qzd4 Qz8c Qz1c5 Qz362 Qz378.
Import Qz1928 Qz1929 Qz192a Qz144e Qze0 Qzc5b Qz144d Qz1450 Qz192b Qz1900 Qz18ff.
Import Qz192f Qz104d Qz18d9 Qz1930 Qz383 Qz71f Qz10 Qzc Qzf.
Import Qz1931 Qz18f5 Qz18f6 Qz101e Qzc5c.
Definition array_updates_for {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall block rows site caller args tx rc mark top n,
reached Qz1e.entry_call start block_body block ->lreach block_body block site caller ->
calls_here site(strlit "build_mpt_indexed")args ->select_args args ->reached Qz1e.entry_call start receipt_tail rows ->
lreach receipt_tail rows site caller ->has_word caller(strlit "txs")tx ->has_word caller(strlit "rcs")rc ->
has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->heap_ptr_at rows top ->
heap_ptr_at caller mark ->w2n top<=w2n mark<=w2n heap_limit ->
(forall head en last ret i,reached receipt_tail rows tx_loop head ->enters_loop tx_guard head=true ->
has_word head(strlit "i")(n2w i) ->i<n ->reached tx_iteration(dec_clock head) tx_body en ->
has_word en(strlit "index")(n2w i) ->evaluate(tx_body,en)=(Some(panSem.Return ret),last) ->
processor_return_room last mark ->output_descriptor_prefixes en tx rc mark i ->output_descriptor_prefixes last tx rc mark(i+1)) /\
(forall head last,reached receipt_tail rows tx_loop head ->has_word head(strlit "i")(n2w 0) ->
evaluate(tx_loop,head)=(None,last) ->reached receipt_tail rows tx_loop_tail last ->lreach tx_loop_tail last site caller ->
output_descriptor_prefixes last tx rc mark n ->output_descriptor_prefixes caller tx rc mark n).


Definition execution_output_args(args:list(exp 64)):=Some args=List.nth_error execute_builder_args 0 \/Some args=List.nth_error execute_builder_args 1.
Definition selected_array_values {F}(select_args:list(exp 64)->Prop)(start:state 64 F):=forall en site caller key root arr n mark,
reached Qz1e.entry_call start(function_body guestFn_execute_block)en ->
lreach(function_body guestFn_execute_block)en site caller ->
((key=strlit "txs" /\root=strlit "txroot") \/(key=strlit "rcs" /\root=strlit "rroot")) ->
select_args [Var Local key;Var Local(strlit "ntx");Var Local root] ->
calls_here site(strlit "build_mpt_indexed")[Var Local key;Var Local(strlit "ntx");Var Local root] ->
has_word caller key arr ->has_word caller(strlit "ntx")(n2w n) ->n<=2^32 ->
heap_ptr_at caller mark ->w2n arr+16*n<=w2n mark ->indexed_descriptor_values caller arr mark n.
Theorem selected_values_from_array_updates select_args input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->array_updates_for select_args start ->selected_array_values select_args start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices Selected Here Arr Count Small Hp Fit.
set(args:=[Var Local key;Var Local(strlit "ntx");Var Local root])in *.
destruct(initialized_execution_array_rows input ctxt s0 k block site caller args D Sites At Path Here)
as(source & rows & tx & rc & n & top & Pub & Rows & Trail & Tx & Rc & N & _ & _ & Size & Left & Right & Cap & Heap).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ Rows)as C.
assert(C0:code caller=guest_table)by exact(lreach_code _ _ _ _ C Trail).
destruct(execution_descriptor_frontier rows caller site args top C0 Trail Here Heap Cap)as(mark' & H & Bounds).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Same:n=count).
{ unfold has_word in N,Count;rewrite Count in N;injection N as Eq.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
subst count.
destruct(Updates block rows site caller args tx rc mark top n At Path Here Selected Rows Trail Tx Rc N Size Left Right Heap Hp Bounds)as(Process & Post).
destruct(first_mark_run tx_loop_mark(strlit "build_mpt_indexed")receipt_tail(Seq tx_loop tx_loop_tail)rows caller site args eq_refl Trail Here)as(head & Prefix & Rest).
pose proof(lreach_reached _ _ _ _ (caller_path_lexical _ _ _ _ _ Prefix))as Initial.
pose proof(reached_child _ _ _ _ _ _ Initial (seq_left_run tx_loop tx_loop_tail head))as Loop.
destruct(final_call_before_withdrawals head caller tx_loop tx_loop_tail site args ltac:(change(~In args []);auto) Rest Here)as(last & Run & _ & Tail).
pose proof(reached_first_ordinal start head M (reached_trans _ _ _ _ _ _ Rows Initial))as Ix.
assert(Num:has_word head(strlit "ntx")(n2w n)).
{ unfold has_word in *;rewrite <-(lreach_lkeep (strlit "ntx") (Seq tx_loop tx_loop_tail) head site caller eq_refl Rest);exact N. }
assert(Final:output_descriptor_prefixes last tx rc mark n).
{ apply(bounded_arrays_with_return_room receipt_tail rows head last tx rc mark n C Loop Run Ix Num Size);[| |exact Process].
{ intros low Floor;apply(builder_after_loop_room last caller site args mark low);try assumption.
rewrite(evaluate_code_invariant _ _ _ _ Run);exact(path_code _ _ C _ _ Loop). }
intros u d z val i Site Active Index Bound Body Eval Pair.
pose proof(reached_trans _ _ _ _ _ _ Site (active_transaction_iteration u Active))as R.
apply(decoder_keeps_output_prefixes input ctxt s0 k rows d z tx rc mark top i val D Sites Rows Heap Cap
(reached_trans _ _ _ _ _ _ R Body));try assumption;lia. }
pose proof(reached_child _ _ _ _ _ _ Initial(seq_right_run _ _ _ _ Run))as After.
destruct(Post head last Loop Ix Run After Tail Final)as(A & B).
destruct Choices as[(-> & _)|(-> & _)];unfold has_word in *;[rewrite Tx in Arr|rewrite Rc in Arr];injection Arr as <-;assumption.
Qed.
Theorem execution_array_values_from_selected_updates input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->array_updates_for execution_output_args start ->execution_array_values start.
Proof.
intros D start Sites Updates block site caller key root arr count mark At Path Choices.
apply(selected_values_from_array_updates execution_output_args input ctxt s0 k D Sites Updates
block site caller key root arr count mark At Path Choices).
destruct Choices as[(-> & ->)|(-> & ->)];[left|right];reflexivity.
Qed.
End Qz1932.

Module Qz1933.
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
Import Qz1011 Qz144a Qzb5c Qzb5b Qz159 Qz8f3 Qzb1e Qz4f Qz1.
Import Qz144b Qz144d Qz1c2.
Local Transparent guest_table.
Local Opaque guestAst.
Import Qz1932 Qz1900 Qz18f5 Qz18f6 Qz173 Qz8ad Qz1773 Qz18ff Qz1c5 Qz23 Qze1.
Import SourceSemantics.
Import panProps.
Import Qzc5b.
Definition transaction_builder_args : list(exp 64) := [Var Local(strlit "txs");Var Local(strlit "ntx");Var Local(strlit "txroot")].
Definition selects_transaction (args:list(exp 64)) := args=transaction_builder_args.
Local Lemma transaction_builder_owner {F}(start caller:state 64 F)site:
code start=guest_table ->reached Qz1e.entry_call start site caller ->
calls_here site(strlit "build_mpt_indexed")transaction_builder_args ->
exists block,reached Qz1e.entry_call start block_body block /\lreach block_body block site caller.
Proof.
intros C Path Here.
destruct(activation_split _ _ _ _ Path)as[Local|(p & initial & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _ (allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached Qz1e.entry_call start pc(set_locals bindings(dec_clock initial))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[calls_here]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration (functions guestAst) name params pc r (strlit "build_mpt_indexed") transaction_builder_args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite (proj1 ProofBatch0067.Qz144b.lists_checked) in M.
destruct ProofBatch0067.Qz144b.declarations as(B & S);destruct ProofBatch0067.Qz144b.lists_checked as(_ & BA & _).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=function_body guestFn_payload_header)by congruence;subst pc.
rewrite BA in A;destruct A as[Bad|[Bad|[]]];discriminate Bad.
- rewrite S in Decl;assert(T:pc=block_body)by(unfold block_body;congruence);subst pc;eauto.
Qed.

Theorem transaction_inputs_from_selected_values input ctxt s0 k site caller ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->selected_array_values selects_transaction start ->
reached Qz1e.entry_call start site caller ->calls_here site(strlit "build_mpt_indexed")transaction_builder_args ->
Qz81.entry_call caller(strlit "build_mpt_indexed")transaction_builder_args(function_body guestFn_build_mpt_indexed)ls One ->
execution_index_inputs start(set_locals ls(dec_clock caller)).
Proof.
intros D start Sites Values At Here Enter.
pose proof(evaluate_decls_functions _ guestAst s0 D)as C0.
destruct(transaction_builder_owner start caller site C0 At Here)as(block & En & Path).
destruct(initialized_execution_arrays input ctxt s0 k block site caller transaction_builder_args D Sites En Path Here)
as(source & rows & tx & rc & n & top & _ & Tail & Tx & Rc & N & Order & _ & Bound & Left & Right & Fit & Hp).
pose proof(path_code _ start C0 _ _ At)as C.
destruct(execution_descriptor_frontier rows caller site transaction_builder_args top C Tail Here Hp Fit)as(mark & Mark & High & Cap).
assert(Room:w2n tx+16*n<=w2n mark)by lia.
pose proof(Values block site caller (strlit "txs")(strlit "txroot")tx n mark En Path (or_introl(conj eq_refl eq_refl))
eq_refl Here Tx N Bound Mark Room)as V.
pose proof Enter as(vs & Args & Lookup & Tick).
destruct(Qz1900.mapped_three_args (eval caller) (Var Local(strlit "txs"))(Var Local(strlit "ntx"))(Var Local(strlit "txroot")) _ _ _ Tx N Args)as(out & A).
destruct(entry_locals caller _ _ _ _ _ _ _ _ _ C builder_decl Enter A)as(_ & ->).
exists mark,tx,n;split;[|split;[intros _;exact Order|exact Cap]].
unfold indexed_descriptor_call;split;[exact Mark|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room V))]]].
Qed.
End Qz1933.

Module Qz1934.
Import Qze3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz144d Qz18e5 Qz18f0 Qz18f4 Qz1900 Qz1c2 Qz144b Qz1773 Qz378 Qz159 Qze1 Qz5 Qz3 Qz81 Qz1010 Qz31e Qz4f Qz1 Qz101e Qz1011 Qz1e Qz8ad Qz18 Qz450 Qz173 Qz23 Qz44f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1901 Qze7 Qz18e4.
Import Qz1902 Qz1903 Qz1933 Qz1932 Qz1450 Qz104d Qz3ad Qz3ac Qz5bf Qz600 Qz144e Qz64f Qze0 Qz144f Qzc5b Qz3ab.
Import Qz1c3 Qzfdf Qz18d7 Qz18cb Qz144c Qzc5f Qz18d5 Qz18d9 Qz18f5.
Local Lemma descriptor_lower_bound input ctxt s0 k block caller site args tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start block_body block ->
lreach block_body block site caller ->calls_here site(strlit "build_mpt_indexed")args ->
has_word caller(strlit "txs")tx ->w2n sponge_frontier<=w2n tx /\start_key_before start tx.
Proof.
intros D start Sites Block Path Here Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
destruct(prefix_before_calls_sound _ _ _ _ block caller _ _ receipt_binding_before_builders Path Here)as(u & At & To).
destruct(reached_array_publication_locals start u M Base Sites (reached_trans _ _ _ _ _ _ Block At))
as(bo & arr & w & hp & (init & Seen & Heap) & A & _ & _ & _ & _ & Gap & _).
pose proof(lreach_lkeep (strlit "txs") receipt_alloc u site caller eq_refl To)as Same.
unfold has_word in Tx,A;rewrite Same,A in Tx;injection Tx as <-.
destruct(output_record_permanent_floor start init output_init M Base eq_refl Seen)as(ptr & H & Low & _).
unfold heap_ptr_at in Heap;rewrite Heap in H;injection H as <-.
pose proof(initialized_output_key_floor input ctxt s0 k init bo D M Seen Heap)as Keys.
split;[lia|intros key K;specialize(Keys key K);lia].
Qed.
Definition output_prefix_frame tx rc mark n := separating_conjunction
(descriptor_prefix_assertion tx mark n)(descriptor_prefix_assertion rc mark n).
End Qz1934.

Module Qz1935.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz18df Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz18d7 Qz18d5 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Definition receipt_suffix_writers(f:mlstring):=existsb(fun k=>bool_decide(f=k))
(map strlit ["lst_push";"clear_account_preserving_balance";"incorporate_tx_into_block"]).


Definition log_store(p:prog 64):=match p with
|Store(Var Local x)_=>bool_decide(x=strlit "slot") ||bool_decide(x=strlit "rl")
|Store(Op asm.Add[Var Local x;_])_=>bool_decide(x=strlit "stable_logs") ||bool_decide(x=strlit "stable_lp")
|_=>false end.
Import Qz615.


Local Definition log_control p:=log_store p ||memory_only_control p.
Local Definition log_calls f:=receipt_suffix_writers f ||bool_decide(f=strlit "lst_new") ||returning_memory_reader 8 f.
Local Example receipt_suffix_checked:checked_frame_control log_control log_calls receipt_encoding_suffix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1935.

Module Qz1936.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz18df Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz18d7 Qz18d5 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qzfeb Qz327 Qz31f Qz62f Qz333 Qz5bf Qz74 Qz150.
Definition array_tail_origins mark parent :=
origins_checked mark parent no_origin /\
excludes_site (disallowed_parent mark parent) (fun _=>true) receipt_tail=true /\
mark receipt_tail=false.
Example array_tail_stable_origins :
array_tail_origins stable_write_mark stable_write_seq /\ array_tail_origins stable_write_seq stable_alloc_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma array_tail_parent {F} mark parent (s u:state 64 F) q :
array_tail_origins mark parent -> code s=guest_table ->
reached receipt_tail s q u -> mark q=true ->
exists p v,reached receipt_tail s p v /\ child_run p v q u /\ parent p=true.
Proof.
intros ((D & P) & Root & Off) C At Mark.
destruct(reached_incoming mark parent no_origin D P receipt_tail s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.

Import Qzfe9.
Lemma array_tail_stable_list {F} (s u:state 64 F) (low:N) :
mapped s -> pointer_property(above_floor(low))s ->
reached receipt_tail s stable_length_write u ->
exists hp data,has_word u(strlit "stable_logs")hp /\ low<=w2n hp /\ w2n hp+24<=w2n data<=w2n heap_limit /\ gas_cell u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct array_tail_stable_origins as(First & Second).
destruct(array_tail_parent _ _ _ _ _ First (proj1 M) At eq_refl)as(q & v & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [stable_write_seq] in Q;apply andb_true_iff in Q as(L & R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(array_tail_parent _ _ _ _ _ Second (proj1 M) Seen ltac:(cbn [stable_write_seq];rewrite R;reflexivity))
as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [stable_alloc_site] in B.
apply andb_true_iff in B as(Names & _);apply andb_true_iff in Names as(K & N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ Prev)as C.
inversion Link;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as Bad;discriminate Bad end.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
pose proof H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup) as BodyEq; subst;
assert(Inside:reached receipt_tail s (function_body guestFn_lst_new)(set_locals ls(dec_clock x)))by
(eapply reached_child;[exact Prev|eapply bound_run;exact H]) end.
destruct(observed_output_floor incorporation_factory receipt_tail s _ (function_body guestFn_lst_new) low factory_excludes_heap_primitives (proj1 M) ltac:(pose proof receipt_array_cuts;tauto) Floor Inside eq_refl)
as(hp & Heap & Old & Limit).
destruct(heap_list_vector_header (set_locals ls(dec_clock x)) u hp val C Heap Limit ltac:(assumption))
as(cap & _ & -> & Room & Ptr & _).
exists hp,(heap_next hp(n2w 24));split;[apply bind_same|auto].
Qed.


Theorem stable_log_length_frame {F}(rows s:state 64 F) top frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
normal_frame receipt_encoding_suffix s (fun st=>holds frame(memory st)) stable_length_write.
Proof.
intros M H Cap Path Cells u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(array_tail_stable_list rows u (w2n top) M ltac:(exists top;split;[exact H|lia]) Site)
as(hp & data & Ptr & Bound & Room & _).
pose proof(increment_eval _ _ _ (n2w 8) Ptr)as Addr.
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- unfold stable_length_write in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(Var Local(strlit "nl")));[|injection E as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- apply(store_above u t _ (Var Local(strlit "nl")) _ (w2n top)(path_mapped _ _ _ _ M Site) Addr).
+ rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia.
+ exact E.
+ lia.
Qed.
End Qz1936.

Module Qz1937.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz18df Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz18d7 Qz18d5 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qzfeb Qz327 Qz31f Qz62f Qz333 Qz5bf Qz74 Qz150.
Import Qz1936 Qz1058 Qz32a Qz876 Qz1d0 Qz64 Qz4f9 Qz40 Qz31b.
Local Example stable_read_origin:array_tail_origins stable_read_mark stable_length_before_read.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Theorem array_tail_buffer_read {F}(s u:state 64 F)(low:N) q v:
mapped s -> pointer_property(above_floor(low))s ->
reached receipt_tail s (Dec(strlit "stable_lp")One stable_ptr_read q)u ->
eval u stable_ptr_read=Some v ->
exists data,v=ValWord data /\low<=w2n data<=w2n heap_limit.
Proof.
intros M Floor At V.
destruct(array_tail_parent _ _ _ _ _ stable_read_origin (proj1 M) At eq_refl)as(p & x & Seen & Edge & Q).
destruct p;try discriminate Q;cbn [stable_length_before_read] in Q;apply andb_true_iff in Q as(A & B).
apply stable_store_syntax in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached receipt_tail s stable_length_write x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(array_tail_stable_list s x low M Floor Site)as(hp & data & H & Old & Room & Ptr).
assert(Pos:has_word u(strlit "stable_logs")hp).
{ unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H. }
pose proof(increment_eval _ _ _ (n2w 8) H)as Addr.
assert(Cell:gas_cell u hp 0=panSem.Word data).
{ unfold gas_cell in *;rewrite(store_above x u _ (Var Local(strlit "nl")) _ (w2n hp+8)
(path_mapped _ _ _ _ M Site) Addr ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia) Write).
- exact Ptr.
- rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(list_field_value u _ _ _ _ _ Pos Cell V)|lia].
Qed.
Theorem array_tail_copy_destination {F}(s u:state 64 F) (low:N):
mapped s ->pointer_property(above_floor(low))s ->
reached receipt_tail s stable_element_store u ->
exists dst,eval u(log_index_address(strlit "stable_lp"))=Some(ValWord dst) /\low<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & _ & Bad & _ & Ex).
assert(Root:before_cut stable_read_mark stable_element_mark (fun _=>true) receipt_tail=true)by reflexivity.
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;change(In(read_signature p)[stable_signature])in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(array_tail_buffer_read s x low _ val M Floor Seen V)as(data & -> & Older & Hi) end.
destruct(reach_first _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index (set_var(strlit "stable_lp")(ValWord data)x) _ _ ltac:(exact(path_code _ _ (proj1 M) _ _ Seen)) eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached stable_copy_loop ?st _ _=>assert(Init:stable_cursor st data)end.
{ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with stable_cursor ?st _=>destruct(reachable_stable_cursor st _ data _ (path_mapped _ _ _ _ M Seen) Init R1)as(i & D & I & Fit) end.
exists(data+n2w(i*8))%w;split;[exact(log_index_value u _ data i D I)|rewrite frame_slot_offset by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store u
ltac:(eapply child_code;[|exact E1];exact(path_code _ _ (proj1 M) _ _ Seen)) Off R1)as X;discriminate X end.
Qed.

Import Qz1935.
Definition vector_slot_store p:=match p with Store(Var Local _) _=>log_store p|_=>false end.
Definition stable_log_store p:=log_store p &&negb(vector_slot_store p).
Local Example two_stable_stores:guest_sites stable_log_store receipt_tail=[stable_length_write;stable_element_store].
Proof. vm_compute;reflexivity. Qed.
Theorem stable_log_store_frame {F}(rows s:state 64 F)top frame p:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->stable_log_store p=true ->
normal_frame receipt_encoding_suffix s (fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u t r At E Good Held.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Site Mark)as Member.
rewrite two_stable_stores in Member;destruct Member as[<-|[<-|[]]].
- exact(stable_log_length_frame rows s top frame M H Cap Path Cells u t r At E Good Held).
- destruct(array_tail_copy_destination rows u (w2n top) M ltac:(exists top;split;[exact H|lia]) Site)as(dst & Addr & Old).
apply(holds_local frame(memory u)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
+ unfold stable_element_store in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Addr in E;cbn[ValWord]in E.
destruct(eval u(panLang.Load One(log_index_address(strlit "lp"))));[|injection E as _ <-;reflexivity].
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
+ exact(store_above u t _ _ dst (w2n top)(path_mapped _ _ _ _ M Site) Addr Old E a ltac:(lia)).
Qed.
End Qz1937.

Module Qz1938.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz18df Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz18d7 Qz18d5 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1935 Qzbb3 Qze0 Qz18de Qzbb4 Qz64f Qzb5b.
Import Qz1937 Qz17a Qz54.




Definition transaction_to_receipt_frames {F}(en:state 64 F)tx rc mark i:=
forall v u,reached tx_body en descriptor_tail v ->caller_path(bind_key(strlit "rc"))receipt_encoding_binding u descriptor_tail v ->
indexed_descriptor_values v tx mark(i+1) ->indexed_descriptor_values v rc mark i ->
indexed_descriptor_values u tx mark(i+1) /\indexed_descriptor_values u rc mark i.
End Qz1938.

Module Qz1939.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qz600 Qz18dd Qz18d9 Qz1934 Qz18d7 Qz18d5 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qzbb3 Qzbb4 Qz18de Qz18df Qze0 Qz54.
Import Qzded Qz770 Qz631 Qzfe7.
Inductive descriptor_factory:= log_list | fresh_table | transaction_environment | fresh_message.
Definition descriptor_factory_name k:=match k with log_list=>strlit "lst_new"|fresh_table=>strlit "htab_new"
|transaction_environment=>strlit "te_new"|fresh_message=>strlit "msg_new" end.
Definition descriptor_factory_body k:=function_body(match k with log_list=>guestFn_lst_new|fresh_table=>guestFn_htab_new
|transaction_environment=>guestFn_te_new|fresh_message=>guestFn_msg_new end).
Definition descriptor_factories f:=existsb(fun k=>bool_decide(f=descriptor_factory_name k))[log_list;fresh_table;transaction_environment;fresh_message].
Local Definition factory_start(p:prog 64):=match p with DecCall k One f [Const _] _=>bool_decide(f=strlit "alloc") &&
existsb(fun x=>bool_decide(k=x))(map strlit ["l";"t";"te";"m"])|_=>false end.
Local Example factory_floor_check:forallb(excluded_entry factory_start Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example factory_entries:forall k,factory_start(descriptor_factory_body k)=true /\
exists ps,FLOOKUP guest_table(descriptor_factory_name k)=Some(ps,(descriptor_factory_body k,One)).
Proof. destruct k;split;first[reflexivity|eexists;vm_compute;reflexivity]. Qed.
Theorem descriptor_factory_frames {F}(rows s:state 64 F)root top frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows root s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->
returning_frame_calls root s(fun st=>holds frame(memory st))descriptor_factories.
Proof.
intros M H Cap Path Cells f vs p ls rt Factory Look u z v At Run Before.
apply existsb_exists in Factory as(k & _ & Eq);apply bool_decide_spec in Eq;subst f.
destruct(factory_entries k)as(Mark & ps & Fn).
assert(Eq:p=descriptor_factory_body k)by(eapply(mapped_body rows _ _ _ _ _ _ _ _ (proj1 M) Fn);rewrite(proj1 M);exact Look);subst p.
pose proof(reached_trans _ _ _ _ _ _ Path At)as To.
destruct(observed_output_floor factory_start receipt_tail rows u (descriptor_factory_body k) (w2n top) factory_floor_check (proj1 M)
ltac:(pose proof receipt_array_cuts;tauto) ltac:(exists top;split;[exact H|lia]) To Mark)as(hp & Heap & Old & Limit).
pose proof(path_mapped _ _ _ _ M To)as Mu.
apply(holds_local frame(memory u)(memory z));[|exact Before];intros a Own;specialize(Cells a Own).
destruct k;cbn[descriptor_factory_body]in Run.
- exact(fresh_list_keeps_cell u z hp _ a Mu Heap Limit ltac:(lia) Run).
- exact(fresh_table_keeps_cell u z hp _ a Mu Heap Limit ltac:(lia) Run).
- destruct(new_environment_heap_prefix u z v (proj1 Mu) Run)as(ptr & P & _ & Keep).
unfold heap_ptr_at in P,Heap;rewrite Heap in P;injection P as <-;apply Keep;[change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
- destruct(new_message_heap_prefix u z v (proj1 Mu) Run)as(ptr & P & _ & Keep).
unfold heap_ptr_at in P,Heap;rewrite Heap in P;injection P as <-;apply Keep;[change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia|lia].
Qed.
End Qz1939.

Module Qz193a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz18d7 Qz18d5 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qzbb3 Qzbb4 Qz18de Qz18df Qze0 Qz54.


Definition counter_write(p:prog 64):=match p with
|Store(Op asm.Add[Var Global k;Const off])(Op _ _)=>bool_decide(k=strlit "bo") && (w2n off<=?80)
|_=>false end.


Definition transaction_mutator f:=existsb(fun k=>bool_decide(f=k))(map strlit
["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"create_ether";"get_account";"htab_new";"htab_set";
"increment_nonce";"keccak256";"lst_new";"memcpy";"msg_new";"process_message_call";"recover_sender_with_chain_id";
"set_account_balance";"te_new";"udiv_small5";"validate_transaction"]).
Local Definition middle_calls f:=if transaction_mutator f then true else returning_memory_reader 8 f.


Lemma counter_write_location p:counter_write p=true ->exists off op xs,
p=Store(Op asm.Add[Var Global(strlit "bo");Const off])(Op op xs) /\w2n off<=80.
Proof.
destruct p;try discriminate;unfold counter_write;repeat match goal with
| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K & N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto 8.
Qed.
Lemma middle_counter_frame {F}(en:state 64 F)bo frame p:
code en=guest_table ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
(forall a,cells frame a ->w2n bo+88<=w2n a) ->
counter_write p=true ->normal_frame tx_body en (fun st=>holds frame(memory st))p.
Proof.
intros C Bo Cells Mark;destruct(counter_write_location p Mark)as(off & op & xs & -> & Bound).
intros s t r At E Good Held.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) At))as K.
assert(A:eval s (Op asm.Add[Var Global(strlit "bo");Const off])=Some(ValWord(bo+off)%w)).
{ rewrite <-(n2w_w2n off);apply gas_address_eval;rewrite K;exact Bo. }
apply(holds_local frame(memory s)(memory t));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(eval s(Op op xs))as[v|]eqn:V.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity. }
destruct(op_returns_word s _ _ _ V)as[w ->];destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V E)as(_ & _ & Keep);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;rewrite <-(n2w_w2n off),frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qz193a.

Module Qz193b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.
Import Qz105c Qz1059 Qz1058 Qz32a Qz105a Qz31f Qz327 Qz1935 Qz1938 Qz710 Qz473 Qz1937 Qzfeb Qz1057 Qz1043.
Definition suffix_origins mark parent:=
origins_checked mark parent no_origin /\
excludes_site(disallowed_parent mark parent)(fun _=>true)receipt_encoding_suffix=true /\mark receipt_encoding_suffix=false.
Lemma suffix_parent {F} mark parent(s u:state 64 F)q:suffix_origins mark parent ->code s=guest_table ->
reached receipt_encoding_suffix s q u ->mark q=true ->
exists p v,reached receipt_encoding_suffix s p v /\child_run p v q u /\parent p=true.
Proof.
intros ((D & P) & Root & Off) C At Mark.
destruct(reached_incoming mark parent no_origin D P receipt_encoding_suffix s u q C Root Off At Mark)
as(p & v & Seen & Edge & [Ok|(f & args & ls & rt & Bad & _)]);[eauto|discriminate Bad].
Qed.
Example suffix_push_origins:forall stable,
suffix_origins(pushed_store_mark stable)(pushed_store_parent stable) /\
suffix_origins(pushed_store_parent stable)push_parent_mark /\
map bound_call_signature(guest_sites(immediate_mark(pushed_store_parent stable))receipt_encoding_suffix)=
[receipt_push_signature stable;receipt_push_signature stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition suffix_vector_slots {F}(s:state 64 F) frame:=forall stable tail u l,
reached receipt_encoding_suffix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->returning_log_slot u l (cells frame).

Theorem suffix_destination_separate {F}stable (s u:state 64 F) frame dst:
code s=guest_table ->suffix_vector_slots s frame ->reached receipt_encoding_suffix s (pushed_store stable)u ->
eval u (Var Local(list_slot_name stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(suffix_push_origins stable)as(First & Second & Shapes).
assert(Mark:pushed_store_mark stable(pushed_store stable)=true)by(destruct stable;reflexivity).
destruct(suffix_parent _ _ _ _ _ First C At Mark)as(q & y & Seen & Edge & Q).
destruct q;try discriminate Q.
cbn [pushed_store_parent]in Q;apply andb_true_iff in Q as(L & R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:pushed_store_parent stable(Seq(pushed_store stable) q2)=true)by(cbn [pushed_store_parent];rewrite Mark,R;reflexivity).
destruct(suffix_parent _ _ _ _ _ Second C Seen SeqMark)as(p & x & Prev & Link & B).
destruct p;try discriminate B;cbn [push_parent_mark]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct H as(vs & _ & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup) as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>
pose proof(reached_selected (immediate_mark(pushed_store_parent stable)) _ _ _ cmd C Prev SeqMark)as Mem;
pose proof(in_map bound_call_signature _ _ Mem)as Sig;rewrite Shapes in Sig;
assert(Eq:bound_call_signature cmd=receipt_push_signature stable)by(destruct Sig as[<-|[<-|[]]];reflexivity) end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _ =>
destruct(receipt_push_entry stable _ _ _ _ Cx H)as(l0 & Operand & Body & State);subst;rewrite State in * end.
rewrite Eshape in Prev.
match goal with H:evaluate(function_body guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _ =>
destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr & Value & Keep)end.
rewrite Value in Addr.
cbn [eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as <-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
Import Qzfe5 Qzae5 Qzef Qz1014 Qzfc.
Example suffix_payload_sites:
suffix_origins(payload_mark receipt_log_pointer)(payload_parent receipt_log_pointer) /\
forallb(excluded_entry(payload_parent receipt_log_pointer) outside_transaction_entry)(functions guestAst)=true /\
checked_spine(payload_parent receipt_log_pointer)outside_transaction_entry receipt_encoding_suffix=true /\
shape_spine(payload_parent receipt_log_pointer)(payload_name receipt_log_pointer)(payload_accept receipt_log_pointer)false receipt_encoding_suffix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem typed_suffix_store {F}(s u:state 64 F) a e v:
code s=guest_table ->reached receipt_encoding_suffix s (Store a e) u ->payload_mark receipt_log_pointer (Store a e)=true ->
eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct suffix_payload_sites as(Origin & Closed & Check & Shape).
destruct(suffix_parent _ _ _ _ _ Origin C At Mark)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ (accepted_payload_shape receipt_log_pointer) Way false Shape ltac:(discriminate))as(raw & Var & Sh).
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
cbn [payload_mark]in Mark.
repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
apply andb_true_iff in Mark as(_ & Mark);apply bool_decide_spec in Mark;subst.
cbn[payload_name]in Var;destruct(shaped_one raw Sh)as(w & ->);cbn [eval]in V;rewrite Var in V;injection V as <-;eauto.
Qed.
End Qz193b.

Module Qz193c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz105c Qz1059 Qz1058 Qz32a Qz105a Qz31f Qz327 Qz1935 Qz1938 Qz710 Qz473 Qz1937 Qzfeb Qz1057 Qz1043 Qz17a Qz1c5.
Definition other_receipt_writers f:=receipt_suffix_writers f && negb(bool_decide(f=strlit "lst_push")).
Local Example actual_push_signatures:map bound_call_signature(collect_sites push_command receipt_encoding_suffix)=
[receipt_push_signature false;receipt_push_signature true].
Proof. reflexivity. Qed.
Local Example actual_slot_stores:collect_sites vector_slot_store receipt_encoding_suffix=[pushed_store false;pushed_store true].
Proof. reflexivity. Qed.
Local Lemma vector_store_frame {F}(s:state 64 F)frame stable:
code s=guest_table ->suffix_vector_slots s frame ->
normal_frame receipt_encoding_suffix s(fun st=>holds frame(memory st))(pushed_store stable).
Proof.
intros C Slots u z r At E Good Held.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own.
unfold pushed_store in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u(Var Local(list_slot_name stable)))as[[[dst]| | ]|]eqn:A;try solve[injection E as _ <-;reflexivity].
destruct(eval u(push_store_payload stable))as[val|]eqn:V;[|injection E as _ <-;reflexivity].
assert(Scalar:exists w,val=ValWord w).
{ destruct stable;[exact(typed_suffix_store s u _ _ val C At eq_refl V)|exact(scalar_load_word _ _ _ V)]. }
destruct Scalar as[w ->].
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection E as _ <-;[|reflexivity].
refine(misses_words_sound _ _ _ _ _ _ _ W);split;[exact(suffix_destination_separate stable s u frame dst C Slots At A a Own)|exact Logic.I].
Qed.
Local Lemma suffix_push_calls {F}(s:state 64 F)frame:code s=guest_table ->suffix_vector_slots s frame ->
lexical_frame_calls receipt_encoding_suffix s(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "lst_push")).
Proof.
intros C Slots site u f args pc ls rt At Here Allowed Enter z rv Run Held;apply bool_decide_spec in Allowed;subst f.
assert(Push:push_command site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ At Push)as Member.
pose proof(in_map bound_call_signature _ _ Member)as Sig;rewrite actual_push_signatures in Sig.
assert(Bind:exists stable tail,site=DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply push_signature_site;symmetry;exact E. }
destruct Bind as(stable & tail & ->);destruct Here as(_ & <-).
destruct(receipt_push_entry stable u pc ls rt(lreach_code _ _ _ _ C At) Enter)as(l & Operand & -> & State).
rewrite State in Run;destruct(Slots stable tail u l(lreach_reached _ _ _ _ At) Operand z rv Run)as(ptr & _ & Keep).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem receipt_suffix_frame {F}(rows s t:state 64 F)top ret frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->suffix_vector_slots s frame ->
lexical_frame_calls receipt_encoding_suffix s(fun st=>holds frame(memory st))other_receipt_writers ->
holds frame(memory s) ->evaluate(receipt_encoding_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros M H Cap Path Cells Slots Writers Held Run;pose proof(path_code _ _ (proj1 M) _ _ Path)as C.
refine(checked_lexical_frame_control receipt_encoding_suffix s (fun st=>holds frame(memory st)) C Qz1935.log_control Qz1935.log_calls _ _
receipt_encoding_suffix Qz1935.receipt_suffix_checked s t _ (lr0 _ _) Run Logic.I Held).
- intros site u f args pc ls rt At Here Allowed Enter;unfold Qz1935.log_calls in Allowed.
apply Bool.orb_true_iff in Allowed as[Both|Reader].
+ apply Bool.orb_true_iff in Both as[W|New].
* destruct(bool_decide(f=strlit "lst_push"))eqn:Push.
-- exact(suffix_push_calls s frame C Slots site u f args pc ls rt At Here Push Enter).
-- apply(Writers site u f args pc ls rt At Here);[unfold other_receipt_writers;rewrite W,Push;reflexivity|exact Enter].
* apply bool_decide_spec in New;subst f.
exact(call_at_lexical_site _ _ _ _ _ _ _ _ _ _ _ C (descriptor_factory_frames rows s _ top frame M H Cap Path Cells) At Here eq_refl Enter).
+ exact(call_at_lexical_site _ _ _ _ _ _ _ _ _ _ _ C(returning_memory_reader_sound _ _ frame 8 C) At Here Reader Enter).
- intros p Check;apply Bool.orb_true_iff in Check as[Log|Prim];[|apply frame_at_lexical_site;exact(memory_only_control_sound _ _ frame p Prim)].
destruct(vector_slot_store p)eqn:Push.
+ intros u z r At;pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ At Push)as Member;rewrite actual_slot_stores in Member.
destruct Member as[<-|[<-|[]]];eapply vector_store_frame;[exact C|exact Slots|exact(lreach_reached _ _ _ _ At)|exact C|exact Slots|exact(lreach_reached _ _ _ _ At)].
+ apply frame_at_lexical_site;apply(stable_log_store_frame rows s top frame p M H Cap Path Cells);unfold stable_log_store;rewrite Log,Push;reflexivity.
Qed.
End Qz193c.

Module Qz193d.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.
Definition vector_above {F}(s:state 64 F)(top l:word 64):=exists data count cap,
vector_words s l data count cap /\count<=cap /\w2n top<=w2n l /\w2n l+24<=w2n heap_limit /\
w2n top<=w2n data /\w2n data+8*cap<=w2n heap_limit.
Definition suffix_vector_layouts {F}(s:state 64 F)top:=forall stable tail u l,
reached receipt_encoding_suffix s (DecCall(list_slot_name stable)One(strlit "lst_push")(receipt_list_args stable)tail)u ->
eval u (gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->vector_above u top l.
Theorem suffix_vector_slots_above {F}(rows s:state 64 F)top frame:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n heap_limit ->reached receipt_tail rows receipt_encoding_suffix s ->
(forall a,cells frame a ->w2n a+8<=w2n top) ->suffix_vector_layouts s top ->suffix_vector_slots s frame.
Proof.
intros M H Cap Path Cells Layout stable tail u l Site Operand.
destruct(Layout stable tail u l Site Operand)as(data & n & cap & (Base & Count & Capacity) & Size & Header & HeaderEnd & Data & End).
pose proof(reached_trans _ _ _ _ _ _ Path Site)as To.
destruct(observed_output_floor push_parent_mark receipt_tail rows u _ (w2n top) push_excludes_heap_writers (proj1 M)
ltac:(pose proof receipt_array_cuts;tauto) ltac:(exists top;split;[exact H|lia]) To eq_refl)as(hp & Heap & Old & Limit).
change(w2n heap_limit)with 2952790016 in *.
assert(Fit:16*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
refine(log_slot_from_layout u l data hp n cap _ (path_mapped _ _ _ _ M To) Heap Limit Fit Size Base Count Capacity _ _).
- intros Spare a Own [->| ->];specialize(Cells _ Own).
+ rewrite frame_slot_offset in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a Own [(off & In & ->)|(High & _)];specialize(Cells _ Own);[|lia].
destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Cells by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition receipt_suffix_effects {F}(en:state 64 F)tx rc mark top i:=forall s,reached tx_body en receipt_encoding_suffix s ->
suffix_vector_layouts s top /\lexical_frame_calls receipt_encoding_suffix s
(fun st=>holds(output_prefix_frame tx rc mark(i+1))(memory st))other_receipt_writers.
Theorem receipt_preservation_from_layout {F}(rows en:state 64 F)tx rc mark top n i:
mapped rows ->heap_ptr_at rows top ->w2n top<=w2n mark<=w2n heap_limit ->reached receipt_tail rows tx_body en ->
w2n tx+16*n+16<=w2n rc ->w2n rc+16*n+16<=w2n top ->i<n ->
transaction_to_receipt_frames en tx rc mark i ->receipt_suffix_effects en tx rc mark top i ->
process_output_preservation en tx rc mark i.
Proof.
intros M H Cap Path Left Right I Middle Effects;split;[exact Middle|].
intros s t ret Visit Run Pair;destruct(Effects s Visit)as(Layout & Writers).
set(frame:=output_prefix_frame tx rc mark(i+1)).
assert(T:=fun a C=>prefix_cell_range tx mark (i+1) a C ltac:(lia)).
assert(R:=fun a C=>prefix_cell_range rc mark (i+1) a C ltac:(lia)).
assert(Cells:forall a,cells frame a ->w2n a+8<=w2n top)by(intros a [A|A];[destruct(T a A)|destruct(R a A)];lia).
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as To.
enough(Final:holds frame(memory t))by exact(proj2 Final).
apply(receipt_suffix_frame rows s t top ret frame M H ltac:(lia) To Cells (suffix_vector_slots_above rows s top frame M H ltac:(lia) To Cells Layout) Writers);[|exact Run].
split;[intros a A B;destruct(T a A);destruct(R a B);lia|exact Pair].
Qed.
End Qz193d.

Module Qz193e.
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
Import Qz450 Qzd4 Qz1 Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz2e9 Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd22.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd58 Qz54.
Import Qz8f2.
Import Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.

Import Qzd5d Qzd59 Qzd57 Qzc0b Qze97 Qzc0c Qz8d4 Qz6a6 Qz8b7 Qzcc1 Qzcc3 Qzcc2 Qz6f8 Qz8ad Qz5d5 Qze9c Qzefe Qz670 Qzc06.
Import Qzd1f Qzcb0 Qzd20 Qzd21 Qzd23 Qz1653 Qz174e Qzcae Qzef Qz104d Qz1050 Qz13d2 Qzc5b Qzc5f Qz4a Qz378 Qz3ab Qzc5a Qz173 Qze1 Qze0 Qz8c Qz3b8 Qz4f9 Qz4fa Qzfc Qz67 Qz159.
Import Qz150.
Local Definition way {F}(last:state 64 F):=(caller_path beacon_site_mark first_system_site last).
Lemma beacon_factory_binding {F} k key args q(s last:state 64 F) bo limit fields:
mapped s ->output_fields s bo limit fields ->
way last(DecCall key One(block_factory_name k)args q)s ->
exists pc ls rt v z,Qz81.entry_call s(block_factory_name k)args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord v)),z) /\
let bound:=set_var key(ValWord v)(set_locals(locals s)z) in
mapped bound /\output_fields bound bo limit fields /\way last q bound.
Proof.
intros M Live Path;inversion Path;subst.
match goal with Shape:shape_of ?v=One |- _=>destruct(shaped_one v Shape)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|]].
lazymatch goal with Ent:Qz81.entry_call s _ args ?pc ?ls ?rt,E:evaluate(?pc,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
split;[exact(mapped_preserved _ en fin _ E M)|split;[exact(output_factory_fields k s fin args pc ls rt rv bo limit fields M Live Ent E)|eassumption]]end.
Qed.
Lemma beacon_publish_field {F} q(s last:state 64 F) bo limit fields name off value:
mapped s ->output_fields s bo limit fields ->has_word s name value ->off+8<=88 ->
(forall j v,List.In(j,v)fields ->j<>off) ->beacon_site_mark(output_pair_site name off q)=false ->
way last(output_pair_site name off q)s ->
exists next,mapped next /\output_fields next bo limit((off,value)::fields) /\way last q next.
Proof.
intros M Live NameWord Bound Apart Off Path;unfold output_pair_site in Path;inversion Path;subst;try congruence.
lazymatch goal with E:evaluate(Store _ _,_)=(None,?mid) |- _=>
destruct(output_fields_store_scalar s mid bo limit fields off (Var Local name) value Live NameWord ltac:(lia) Apart E)as((B & L & Floor & Kept) & Slot);
exists mid;split;[exact(mapped_preserved _ s mid None E M)|split;[|assumption]] end.
split;[exact B|split;[exact L|split;[exact Floor|]]];intros j x [Eq|Old];[injection Eq as <- <-;exact(conj Bound Slot)|exact(Kept j x Old)].
Qed.
Lemma descriptor_allocation_floor {F}(s z:state 64 F)key args pc ls rt value bytes bo limit fields:
mapped s ->output_fields s bo limit fields ->
extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->Qz81.entry_call s(strlit "alloc")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),z) ->
let bound:=set_var key(ValWord value)(set_locals(locals s)z) in
output_fields bound bo limit fields ->limit<=w2n value /\output_fields bound bo(w2n value+w2n bytes)fields.
Proof.
intros M Live A (vs & V & L & _) E bound Kept;rewrite A in V;injection V as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?en)=_=>destruct(heap_alloc_return en z bytes (ValWord value)(proj1 M) eq_refl E)as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
destruct Live as(_ & Base & (h & Old & Low & Cap) & _);change(heap_ptr_at s value)in H;unfold heap_ptr_at in H;rewrite H in Old;injection Old as <-.
specialize(Grow Cap);destruct Kept as(B & _ & _ & Fields).
split;[exact Low|split;[exact B|split;[lia|split;[|exact Fields]]]].
exists(heap_next value bytes);split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next value bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Local Lemma list_before_beacon {F} key args q(s last:state 64 F)bo limit fields off:
mapped s ->output_fields s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
beacon_site_mark(output_pair_site key off q)=false ->
way last(DecCall key One(strlit "lst_new")args(output_pair_site key off q))s ->
exists next,mapped next /\output_fields next bo limit fields /\way last q next.
Proof.
intros M L Small Apart Unmarked P.
destruct(beacon_factory_binding BlockList key args _ s last bo limit fields M L P)as(pc & ls & rt & val & z & _ & _ & Mb & Live & Path).
destruct(beacon_publish_field q _ last bo limit fields key off val Mb Live (bind_same _ _ _) Small Apart Unmarked Path)as(v & Mv & (B & Bound & Floor & Entries) & Tail).
exists v;split;[exact Mv|split;[|exact Tail]];split;[exact B|split;[exact Bound|split;[exact Floor|]]];intros j x Old;apply Entries;right;exact Old.
Qed.
Local Lemma allocation_before_beacon {F} key args q(s last:state 64 F)bo limit fields off bytes:
mapped s ->output_fields s bo limit fields ->extra.OPT_MMAP(eval s)args=Some[ValWord bytes] ->
off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->beacon_site_mark(output_pair_site key off q)=false ->
way last(DecCall key One(strlit "alloc")args(output_pair_site key off q))s ->
exists next value,limit<=w2n value /\mapped next /\output_fields next bo(w2n value+w2n bytes)((off,value)::fields) /\way last q next.
Proof.
intros M L Args Small Apart Unmarked P.
destruct(beacon_factory_binding BlockAllocate key args _ s last bo limit fields M L P)as(pc & ls & rt & val & z & Ent & Run & Mb & Live & Path).
destruct(descriptor_allocation_floor s z key args pc ls rt val bytes bo limit fields M L Args Ent Run Live)as(Low & New).
destruct(beacon_publish_field q _ last bo _ fields key off val Mb New (bind_same _ _ _) Small Apart Unmarked Path)as(v & Mv & Lv & Tail).
exists v,val;auto.
Qed.
Local Lemma fields_at_beacon {F}(s t:state 64 F)bo limit fields:
mapped s ->output_fields s bo limit fields ->way t bal_initialization_site s ->output_fields t bo limit fields.
Proof.
intros M L Path.
change(way t (Seq setup_builder_call (Seq Skip first_system_site))s)in Path.
inversion Path;subst;try discriminate;match goal with E:evaluate(setup_builder_call,s)=(None,?mid),R:caller_path _ _ _ (Seq Skip _) _ |- _=>
rename E into Call;assert(Lm:output_fields mid bo limit fields);[clear R Path|inversion R;subst;try discriminate;match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end;match goal with Q:caller_path _ _ _ first_system_site _ |- _=>rewrite <-(stopped_caller_state _ _ _ _ _ Q eq_refl);exact Lm end]end.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & mid' & _ & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "bal_init")=Some([],(function_body guestFn_bal_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct L as(B & Gap & Floor & Entries);set(fr:=prior_words limit(memory s)).
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(builder_framed_prior F en mid' bo limit fr rv (fun _ x=>x) M
(conj B(conj Floor (fun a _=>eq_refl))) Run)as(Bf & H & Cells)end.
split;[exact Bf|split;[exact Gap|split;[exact H|]]];intros j x In;destruct(Entries j x In)as(Small & Dom & Slot).
split;[exact Small|split;[change(memaddrs mid' (bo+n2w j)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold gas_cell in *;change(memory mid' (bo+n2w j)%w=panSem.Word x);rewrite Cells;[exact Slot|].
destruct Floor as(h & _ & Fits & _);rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
Local Ltac different_offsets :=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/ _ |- _=>destruct K | K:False |- _=>contradiction | K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem beacon_descriptor_allocations {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start first_system_site b ->
exists pub bo tx rc req n,reached Qz1e.entry_call start receipt_alloc pub /\
has_word pub(strlit "ntx")n /\has_word b(strlit "ntx")n /\
w2n bo+88<=w2n tx /\w2n tx+w2n(array_bytes n)<=w2n rc /\w2n rc+w2n(array_bytes n)<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rc);(24,tx)].
Proof.
intros M B Sites At;destruct array_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(pub & Pub & Trace).
pose proof(path_mapped _ _ _ _ M Pub)as Mp.
pose proof(lexical_prefix _ _ _ _ _ pub b Route Scan(proj1 Mp)Trace)as Trail.
destruct(checked_pair_order _ M B(live_saved_pairs_sound _ (proj1 M) Sites))as(Prior & Saved).
destruct(timed_transaction_array_publication start pub 0 M B Prior Saved Pub (N.le_0_l _))
as(bo & tx & n & hp & Ntx & Bo & Dom & Slot & Gap & Size & H & Cap & _).
assert(Fields:output_fields pub bo(w2n hp)[(24,tx)]).
{ split;[exact Bo|split;[lia|split;[exists hp;split;[exact H|lia]|]]].
intros j x [Eq|[]];injection Eq as <- <-;split;[lia|exact(conj Dom Slot)]. }
assert(Args:extra.OPT_MMAP(eval pub)[count_bytes]=Some[ValWord(array_bytes n)]).
{ cbn[count_bytes extra.OPT_MMAP eval Qze7.loc];rewrite Ntx;change(Some[ValWord((n*n2w 16)+(n2w 16+n2w 0))%w]=Some[ValWord(array_bytes n)]);unfold array_bytes;rewrite (proj1 WORD_ADD_0);reflexivity. }
destruct(allocation_before_beacon (strlit "rcs")[count_bytes] after_receipt_array pub b bo (w2n hp) _ 32 (array_bytes n)
Mp Fields Args ltac:(lia) ltac:(different_offsets) eq_refl Trail)as(v & rc & RcLow & Mv & Fv & Pv).
destruct(list_before_beacon (strlit "logs") _ before_request_array v b bo _ _ 40 Mv Fv ltac:(lia) ltac:(different_offsets) eq_refl Pv)as(w & Mw & Fw & Pw).
destruct(allocation_before_beacon (strlit "reqs")req_args after_request_publish w b bo _ _ 56 (n2w 128)
Mw Fw eq_refl ltac:(lia) ltac:(different_offsets) eq_refl Pw)as(z & req & ReqLow & Mz & Fz & Pz).
set(next:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(list_before_beacon (strlit "rls") _ next z b bo _ _ 72 Mz Fz ltac:(lia) ltac:(different_offsets) eq_refl Pz)as(y & My & Fy & Py).
assert(Final:output_fields b bo(w2n req+128)[(56,req);(32,rc);(24,tx)]).
{ unfold next in Py;inversion Py;subst;try discriminate.
match goal with W:evaluate(Store _ _,_)=(None,?mid) |- _=>
apply(fields_at_beacon mid b bo _ _ (mapped_preserved _ y mid None W My));
[apply(output_fields_store_above y mid bo _ _ 80 _ My Fy ltac:(lia) ltac:(different_offsets) W)|assumption]end. }
assert(Name:has_word b(strlit "ntx")n).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "ntx")pub b Route eq_refl(proj1 Mp)Trace);exact Ntx. }
exists pub,bo,tx,rc,req,n;split;[exact Pub|split;[exact Ntx|split;[exact Name|split;[exact Gap|split;[lia|exact(conj ReqLow Final)]]]]].
Qed.
End Qz193e.

Module Qz193f.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz38a Qzbb3.
Import Qzc59 Qzc58 Qz6f8 Qz8ad.
Import Qzc5b Qz18d4 Qze0 Qz176b Qz3b8 Qz4fa Qzfc.
Import Qz4a6 Qzc5c.
Definition publication_loop_path:=spine_route block_tx_spine receipt_tail.
Example publication_loop_checked:unique_route publication_loop_path block_tx_spine receipt_tail (Seq tx_loop tx_loop_tail).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example publication_after_block_record:
forallb(cut_entry alloc_output_mark ProofBatch0076.Qz18d4.pending_publication before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark ProofBatch0076.Qz18d4.pending_publication before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark ProofBatch0076.Qz18d4.pending_publication before_block_output receipt_tail=false /\
forallb(excluded_entry ProofBatch0076.Qz18d4.pending_publication Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site ProofBatch0076.Qz18d4.pending_publication Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry ProofBatch0076.Qz18d4.pending_publication clear_family)(functions guestAst)=true /\excludes_site ProofBatch0076.Qz18d4.pending_publication clear_family clear_output=true /\
ProofBatch0076.Qz18d4.pending_publication output_init=false /\ProofBatch0076.Qz18d4.pending_publication(Seq clear_output output_tail)=false /\ProofBatch0076.Qz18d4.pending_publication receipt_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz159 Qz4f Qz4ff.
Theorem loop_publication_frontier {F}(start initial:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)initial ->
exists rows bo top,reached Qz1e.entry_call start receipt_tail rows /\reached receipt_tail rows(Seq tx_loop tx_loop_tail)initial /\
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) /\heap_ptr_at rows top /\w2n bo+88<=w2n top<=w2n heap_limit.
Proof.
intros M B Sites I.
destruct(recover_route _ _ _ _ start initial publication_loop_checked (proj1 M) I)as(rows & R & Path).
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
destruct(block_record_at_observer ProofBatch0076.Qz18d4.pending_publication receipt_tail start rows 0 publication_after_block_record M B Pr Sv R (N.le_0_l _))
as(bo & top & Name & Hp & Range).
exists rows,bo,top;split;[exact R|split;[exact(route_reaches _ _ _ _ _ Path)|exact(conj Name(conj Hp Range))]].
Qed.
End Qz193f.

Module Qz1940.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz1c3 Qz5fa Qzfed Qze3 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst message_wrapper.
(* The create_ether premise of ReceiptFieldDestinations.matched_receipt_array_addresses: the
   nibble buffer, the storage key and the permanent sponge all lie below the block record bo, so
   only the account table writers (htab_set/jset/jdel) remain, as receipt_account_leaves for the
   word bo+32. *)
Import Qz1255 Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
Definition block_fresh_site(p:prog 64):=match p with panLang.Call _ f []=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Definition block_fresh_call:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Example fresh_after_block_record:
forallb(cut_entry alloc_output_mark block_fresh_site before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark block_fresh_site before_block_output Qz1e.entry_call=true /\
before_cut alloc_output_mark block_fresh_site before_block_output block_fresh_call=false /\
forallb(excluded_entry block_fresh_site Qz3ad.writer_family)(functions guestAst)=true /\
excludes_site block_fresh_site Qz3ad.writer_family allocate_output=true /\
forallb(excluded_entry block_fresh_site clear_family)(functions guestAst)=true /\excludes_site block_fresh_site clear_family clear_output=true /\
block_fresh_site output_init=false /\block_fresh_site(Seq clear_output output_tail)=false /\block_fresh_site block_fresh_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem block_fresh_preserves_record {F}(start s t:state 64 F) lower bo off:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start block_fresh_call s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(block_fresh_call,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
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
change(memory(state_frame t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(fresh_transaction_preserves en z v (bo+n2w off)%w Ms Exec hp fp sp Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.
End Qz1940.

Module Qz1941.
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
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qz173 Qze3 Qz1e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz38a Qzbb3.
Import Qz31b Qz15eb Qz15ea Qzfc Qzf7 Qz4a6 Qze0 Qz1252 Qz1909 Qz1940 Qz17c Qz2e9 Qz55.
Lemma cut_path_reaches {F} mark target(u:state 64 F) p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
Lemma after_seq_path {F} mark target(u s:state 64 F)p q:mark(Seq p q)=false ->caller_path mark target u (Seq p q)s ->
exists t,evaluate(p,s)=(None,t) /\caller_path mark target u q t.
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.


Import Qz175.
End Qz1941.

Module Qz1942.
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
Import Qz450 Qzd4 Qz1 Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz2e9 Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd22.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd58 Qz54.
Import Qz8f2.
Import Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.

Import Qzd5d Qzd59 Qzd57 Qzc0b Qze97 Qzc0c Qz8d4 Qz6a6 Qz8b7 Qzcc1 Qzcc3 Qzcc2 Qz6f8 Qz8ad Qz5d5 Qze9c Qzefe Qz670 Qzc06.
Import Qzd1f Qzcb0 Qzd20 Qzd21 Qzd23 Qz1653 Qz174e Qzcae Qzef Qz104d Qz1050 Qz13d2 Qzc5b Qzc5f Qz4a Qz378 Qz3ab Qzc5a Qz173 Qze1 Qze0 Qz8c Qz3b8 Qz4f9 Qz4fa Qzfc Qz67 Qz159.
Import Qz150.
Import Qz193e Qz193f Qz18d4 Qz104c Qzfe9 Qz13d1 Qz13d0 Qz1941.
Import Qz51 Qz184.
Local Abbreviation way:=Qz193e.way.
Local Example published_rows_unique:
forallb(excluded_entry ProofBatch0076.Qz18d4.pending_publication outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated ProofBatch0076.Qz18d4.pending_publication outside_beacon p)) Qz1e.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Local Example rows_to_beacon_checked:let route:=spine_route beacon_site_mark receipt_tail in
unique_route route beacon_site_mark receipt_tail first_system_site /\spine_check route beacon_site_mark beacon_site_mark receipt_tail=true.
Proof. vm_compute;split;repeat split;reflexivity. Qed.
Local Lemma vector_before_beacon {F} key q(s b:state 64 F)bo limit fields off:
mapped s ->output_fields s bo limit fields ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
beacon_site_mark(output_pair_site key off q)=false ->
way b(DecCall key One(strlit "lst_new")block_list_args(output_pair_site key off q))s ->
exists next l,limit<=w2n l /\w2n l+24<=w2n(heap_next l(n2w 24)) /\mapped next /\output_fields next bo (w2n(heap_next l(n2w 24))+128)((off,l)::fields) /\way b q next.
Proof.
intros M Live Small Apart No Path.
destruct(beacon_factory_binding BlockList key block_list_args _ s b bo limit fields M Live Path)as(pc & ls & rt & l & z & Ent & Run & Mb & Kept & After).
destruct(block_list_entry s pc ls rt (proj1 M) Ent)as(-> & Eq);rewrite Eq in Run.
destruct Live as(_ & _ & (h & Ptr & Low & Cap) & _).
destruct(heap_list_vector_storage (initial_vector_entry s) z h _ (proj1 M) Ptr Cap Run)as(esz & n & Width & Count & Stop & Bound & Same & Header & _);injection Same as <-.
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Width;injection Width as <-.
change(Some(ValWord(n2w 16:word 64))=Some(ValWord n))in Count;injection Count as <-.
destruct Kept as(Name & Gap & Old & Slots).
assert(Later:output_fields (set_var key(ValWord l)(set_locals(locals s)z)) bo (w2n(heap_next l(n2w 24))+128) fields).
{ split;[exact Name|split;[lia|split;[eexists;split;[exact Stop|exact Bound]|exact Slots]]]. }
destruct(beacon_publish_field q _ b bo _ fields key off l Mb Later (bind_same _ _ _) Small Apart No After)as(next & Mn & Fn & Way).
exists next,l;split;[exact Low|split;[exact(proj1 Header)|auto]].
Qed.
Local Ltac different_offsets :=
intros j x;cbn;let H:=fresh in intro H;
repeat match goal with K:_ \/ _ |- _=>destruct K | K:False |- _=>contradiction | K:(_,_) = (_,_) |- _=>injection K;clear K;intros;subst end;lia.

Theorem first_beacon_vector_allocation_order {F}(start rows b:state 64 F)bo top:
mapped start ->reached Qz1e.entry_call start receipt_tail rows ->heap_ptr_at rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n heap_limit ->
reached Qz1e.entry_call start first_system_site b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs /\w2n logs+24<=w2n(heap_next logs(n2w 24)) /\w2n(heap_next logs(n2w 24))+128<=w2n rls /\allocated_through (w2n(heap_next rls(n2w 24))+128)(globals b) /\leaf_table_slot b bo 40 logs /\leaf_table_slot b bo 72 rls.
Proof.
intros M Rows Hp Name Range First.
destruct rows_to_beacon_checked as(Route & Scan).
destruct(recover_route _ _ _ _ start b Route (proj1 M) First)as(other & Other & Path).
destruct published_rows_unique as(Closed & Static).
assert(other=rows)by(exact(unique_marked_state _ _ Closed Qz1e.entry_call start receipt_tail other rows (proj1 M) Static eq_refl Other Rows));subst other.
pose proof(path_mapped _ _ _ _ M Rows)as Mr.
pose proof(lexical_prefix _ _ _ _ _ rows b Route Scan (proj1 Mr) Path)as Way.
destruct(after_seq_path beacon_site_mark first_system_site b rows (Store(gas_addr(strlit "bo")32)(Var Local(strlit "rcs"))) after_receipt_array eq_refl Way)as(first & Wrote & Rest).
pose proof(proj2(store_keeps_bindings _ _ _ _ Wrote))as G.
assert(Fields:output_fields first bo(w2n top)[])by(split;[now rewrite G|split;[lia|split;[exists top;split;[unfold heap_ptr_at;rewrite G;exact Hp|lia]|intros j x []]]]).
destruct(vector_before_beacon (strlit "logs") before_request_array first b bo _ [] 40 (mapped_preserved _ rows first None Wrote Mr) Fields ltac:(lia) ltac:(different_offsets) eq_refl Rest)as(w & logs & Low & LogHeader & Mw & Fw & Pw).
destruct(Qz193e.allocation_before_beacon (strlit "reqs")req_args after_request_publish w b bo _ _ 56 (n2w 128) Mw Fw eq_refl ltac:(lia) ltac:(different_offsets) eq_refl Pw)as(z & req & Req & Mz & Fz & Pz).
set(next:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(vector_before_beacon (strlit "rls") next z b bo _ _ 72 Mz Fz ltac:(lia) ltac:(different_offsets) eq_refl Pz)as(y & rls & High & StableHeader & My & Fy & Py).
assert(Final:output_fields b bo(w2n(heap_next rls(n2w 24))+128)[(72,rls);(56,req);(40,logs)]).
{ destruct(after_seq_path beacon_site_mark first_system_site b y (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site eq_refl Py)as(mid & W & PathEnd).
apply(Qz193e.fields_at_beacon mid b bo _ _ (mapped_preserved _ y mid None W My)).
- apply(output_fields_store_above y mid bo _ _ 80 _ My Fy ltac:(lia) ltac:(different_offsets) W).
- exact PathEnd. }
destruct Final as(Owner & _ & Credit & Slots).
exists logs,rls;split;[exact Owner|];split;[exact Low|split;[exact LogHeader|split;[lia|split;[exact Credit|split;[exact(proj2(Slots 40 logs ltac:(cbn;auto)))|exact(proj2(Slots 72 rls ltac:(cbn;auto)))]]]]].
Qed.
Theorem first_beacon_vector_headers {F}(start rows b:state 64 F)bo top:
mapped start ->reached Qz1e.entry_call start receipt_tail rows ->heap_ptr_at rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n heap_limit ->
reached Qz1e.entry_call start first_system_site b ->
exists logs rls,FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) /\w2n top<=w2n logs /\w2n top<=w2n rls /\leaf_table_slot b bo 40 logs /\leaf_table_slot b bo 72 rls.
Proof.
intros M Rows Hp Name R First.
destruct(first_beacon_vector_allocation_order start rows b bo top M Rows Hp Name R First)
as(logs & rls & B & L & H & Order & Credit & LS & RS).
exists logs,rls;split;[exact B|split;[exact L|split;[lia|exact(conj LS RS)]]].
Qed.
End Qz1942.

Module Qz1943.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qz378 Qze3 Qz1c6 Qz74 Qz4a Qz51.
Local Opaque guestAst guest_table message_wrapper.
Import Qz104f Qz4a6 Qz3b8 Qz4f9 Qzc5b Qzc5d Qz104e Qze6.
Definition write_block_count:prog 64:=Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")).
Definition count_and_builder:=Seq write_block_count after_output_factories.
Definition count_and_builder_mark(p:prog 64):=match p with
|Seq(Store(Op asm.Add[Var Global k;Const off])(Var Local n))_=>bool_decide(k=strlit "bo") &&bool_decide(off=n2w 80) &&bool_decide(n=strlit "ntx")
|_=>false end.
Definition count_publish_route:=spine_route count_and_builder_mark receipt_alloc.
Example block_count_binding:
unique_route count_publish_route count_and_builder_mark receipt_alloc count_and_builder /\
slot_route(strlit "ntx")count_publish_route receipt_alloc=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_publication_count {F}(start s:state 64 F):
mapped start ->reached Qz1e.entry_call start count_and_builder s ->
exists n,has_word s(strlit "ntx")n.
Proof.
intros M R;destruct block_count_binding as(Route & Slot).
destruct(recover_route _ _ _ _ start s Route (proj1 M) R)as(pub & P & Path).
pose proof(path_code _ _ (proj1 M) _ _ P)as C.
pose proof(lexical_slot _ _ _ _ _ _ _ Route Slot C Path)as Loc.
cbn [count_publish_route spine_route receipt_alloc]in Path;destruct Path as(q & a & [= <-] & Edge & _).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[count_bytes]receipt_tail)pub receipt_tail a)in Edge;
inversion Edge;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct H as(vs & A & _);destruct(count_bytes_read _ _ A)as(n & Ntx & _);exists n;unfold has_word;rewrite Loc;exact Ntx end.
Qed.
End Qz1943.

Module Qz1944.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qz378 Qze3 Qz1c6 Qz74 Qz4a Qz51.
Local Opaque guestAst guest_table message_wrapper.
Import Qz104f Qz1050 Qz1943 Qz104e Qz3b7 Qz55 Qz8f Qz40 Qz1d0 Qzef.
Definition vector_setup_route receipt p:=forall F(start s en:state 64 F)bo low frame,
mapped start ->reached Qz1e.entry_call start p s ->reached p s message_wrapper en ->funded_block_frame s bo low frame ->
(forall x,cells frame x ->w2n x+8<=low) ->
(forall off,vector_offset receipt<off<=80 ->~cells frame(bo+n2w off)%w) ->
exists t,reached Qz1e.entry_call start after_output_factories t /\reached after_output_factories t message_wrapper en /\funded_block_frame t bo low frame.
Lemma global_slot_preserves_frame {F}(s t:state 64 F)bo low frame off e value:
funded_block_frame s bo low frame ->~cells frame(bo+n2w off)%w ->eval s e=Some(ValWord value) ->
evaluate(Store(gas_addr(strlit "bo")off)e,s)=(None,t) ->funded_block_frame t bo low frame.
Proof.
intros(Bo & Floor & Held) Away V Run;destruct(stored_word _ _ _ _ _ _ (gas_address_eval _ _ _ _ Bo) V Run)as(_ & _ & Keep).
pose proof(proj2(store_keeps_bindings _ _ _ _ Run))as G.
split;[now rewrite G|split;[now rewrite G|]];apply(holds_local frame(memory s)(memory t));[|exact Held].
intros x X;apply Keep;intro Eq;subst x;contradiction.
Qed.
Lemma on_setup_store {F}(s en:state 64 F) a e q:
code s=guest_table ->reached (Seq(Store a e)q)s message_wrapper en ->
exists t,evaluate(Store a e,s)=(None,t) /\child_run (Seq(Store a e)q)s q t /\reached q t message_wrapper en.
Proof.
intros C Path;destruct block_output_dominates_messages as(_ & _ & _ & _ & Ex & _ & Mark).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
- pose proof(excluded_reach _ _ Ex _ _ _ _ C (eq_refl:excludes_site message_alloc_head Qz3ad.writer_family(Store a e)=true)Tail);congruence.
- eauto.
Qed.
Lemma vector_count_route receipt:vector_setup_route receipt count_and_builder.
Proof.
intros F start s en bo low frame M Root Path Ready Owned Away.
destruct(reached_publication_count start s M Root)as(n & Ntx).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
destruct(on_setup_store s en _ _ _ C Path)as(t & Write & Edge & Tail).
exists t;split;[eapply reached_child;eassumption|split;[exact Tail|]].
apply(global_slot_preserves_frame s t bo low frame 80 (Var Local(strlit "ntx")) n Ready);[apply Away;destruct receipt;cbn;lia|exact Ntx|exact Write].
Qed.
Definition publish_slot key off q:prog 64:=Seq(Store(gas_addr(strlit "bo")off)(Var Local key))q.
Lemma vector_factory_route receipt k key args off q:heap_list_family(block_factory_name k)=true ->vector_offset receipt<off<=80 ->
vector_setup_route receipt q ->vector_setup_route receipt(DecCall key One(block_factory_name k)args(publish_slot key off q)).
Proof.
intros A O Next F start s en bo low frame M Root Path (Bo & Floor & Held) Owned Away.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(block_list_cuts false)as(_ & _ & _ & _ & Ex & _).
destruct block_output_dominates_messages as(_ & _ & _ & _ & _ & _ & Mark).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & st & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|];inversion Edge;subst.
- match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Ex _ _ _ _ _ _ (proj1 Ms) H A)as No end.
pose proof(excluded_reach _ _ Ex _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) No Tail);congruence.
- match goal with H:shape_of ?v=One|-_=>destruct(shaped_one v H)as[w ->]end.
lazymatch goal with H:Qz81.entry_call _ _ _ _ _ _,W:evaluate(?pr,?st0)=(Some(panSem.Return _),_)|-_=>
destruct(block_factory_frame k _ _ _ _ _ _ _ low frame Ms H Floor Owned Held W)as(Floor' & Post);
pose proof(allowed_callee _ _ (proj1 block_output_name_checked) _ _ _ _ _ _ (proj1 Ms) H ltac:(destruct k;reflexivity))as Ok;
pose proof(run_keeps_key _ _ (proj1 block_output_name_checked)(pr,st0)(proj1 Ms) Ok _ _ W)as G end.
lazymatch type of Tail with reached _ ?c _ _=>set(caller:=c)in * end.
assert(Croot:reached Qz1e.entry_call start(publish_slot key off q)caller)by(eapply reached_child;[exact Root|exact Edge]).
assert(Ready:funded_block_frame caller bo low frame)by(split;[unfold caller;cbn [set_var set_locals globals];rewrite G;exact Bo|exact(conj Floor' Post)]).
destruct(on_setup_store caller en _ _ _ (path_code _ _ (proj1 M) _ _ Croot) Tail)as(t & Write & Put & Rest).
apply(Next F start t en bo low frame M (reached_child _ _ _ _ _ _ Croot Put) Rest
(global_slot_preserves_frame caller t bo low frame off (Var Local key) w Ready (Away off O)(bind_same _ _ _)Write) Owned Away).
Qed.
Theorem published_vector_route:forall receipt,vector_setup_route receipt(vector_continuation receipt).
Proof.
intros [];first[apply vector_count_route|apply(vector_factory_route false BlockAllocate (strlit "reqs") _ 56);[reflexivity|cbn;lia|]];
first[apply vector_count_route|apply(vector_factory_route false BlockList (strlit "rls") _ 72);[reflexivity|cbn;lia|apply vector_count_route]].
Qed.
End Qz1944.

Module Qz1945.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qzcae Qz3ab Qz378 Qze3 Qz1c6 Qz74 Qz4a Qz51.
Local Opaque guestAst guest_table message_wrapper.
Import Qz104f Qz1050 Qz1943 Qz104e Qz3b7 Qz55 Qz8f Qz40 Qz1d0.
Import Qz1944.
Definition vector_header_cells(l data:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=(l+n2w 0)%w \/ a=(l+n2w 8)%w \/a=(l+n2w 16)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data /\m(l+n2w 8)%w=panSem.Word(n2w 0) /\m(l+n2w 16)%w=panSem.Word(n2w 16)|}.
intros m m' Same (D & N & C);repeat split;rewrite Same;auto.
Defined.
Definition published_vector_frame receipt(bo l data:word 64):=separating_conjunction
(word_points_to(bo+n2w(vector_offset receipt))%w(panSem.Word l))(vector_header_cells l data).
Lemma published_vector_footprint receipt(bo l data:word 64):
w2n bo+88<=w2n l ->w2n l+24<=w2n data ->w2n data+128<=w2n heap_limit ->
(forall x,cells(published_vector_frame receipt bo l data)x ->w2n x+8<=w2n data+128) /\
(forall off,vector_offset receipt<off<=80 ->~cells(published_vector_frame receipt bo l data)(bo+n2w off)%w) /\
disjoint_cells(cells(word_points_to(bo+n2w(vector_offset receipt))%w(panSem.Word l)))(cells(vector_header_cells l data)).
Proof.
intros Bo Header Fit;change(w2n data+128<=2952790016)in Fit.
assert(Off:vector_offset receipt<=72)by(destruct receipt;cbn;lia).
split;[|split].
- intros x [->|[->|[->| ->]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off O [E|[E|[E|E]]];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x -> [E|[E|E]];apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem initialized_vector_canonical {F} receipt(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start message_wrapper en ->lower<=clock en ->
exists t bo l data hp,reached Qz1e.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\gas_cell t bo(vector_offset receipt)=panSem.Word l /\
vector_words t l data 0 16 /\allocated_through(w2n data+128)(globals t) /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp /\data=heap_next l(n2w 24).
Proof.
intros M B P S Enter Time.
destruct(funded_published_vector_canonical receipt start en lower M B P S Enter Time)
as(q & u & bo & l & data & hp & -> & Root & Path & Name & Floor & Ptr & Words & Bo & Header & Room & Heap & Canonical).
destruct(published_vector_footprint receipt bo l data Bo Header ltac:(lia))as(Owned & Away & Sep).
set(frame:=published_vector_frame receipt bo l data)in *.
assert(Ready:funded_block_frame u bo(w2n data+128)frame)by(exact(conj Name(conj Floor(conj Sep(conj Ptr Words))))).
destruct(published_vector_route receipt F start u en bo _ frame M Root Path Ready Owned Away)as(builder & At & To & Init).
destruct(prior_frame_at_first_system start builder en bo _ frame Owned M At To Init)
as(t & Seen & Rest & Global & Limit & _ & Field & HeaderWords).
exists t,bo,l,data,hp;exact(conj Seen(conj Rest(conj Global(conj Field(conj HeaderWords(conj Limit(conj Bo(conj Header(conj Room(conj Heap Canonical)))))))))).
Qed.
Theorem initialized_vector_at_first_system {F} receipt(start en:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start message_wrapper en ->lower<=clock en ->
exists t bo l data hp,reached Qz1e.entry_call start first_system_site t /\reached first_system_site t message_wrapper en /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\gas_cell t bo(vector_offset receipt)=panSem.Word l /\
vector_words t l data 0 16 /\allocated_through(w2n data+128)(globals t) /\
w2n bo+88<=w2n l /\w2n l+24<=w2n data /\w2n data+128<=w2n hp<=w2n heap_limit /\heap_ptr_at en hp.
Proof.
intros M B P S At Time.
destruct(initialized_vector_canonical receipt start en lower M B P S At Time)as(t & bo & l & data & hp & H).
exists t,bo,l,data,hp;tauto.
Qed.
End Qz1945.

Module Qz1946.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.


Definition live_descriptor_vector {F}(s:state 64 F)(top l:word 64):=exists data n cap,
vector_words s l data n cap /\0<cap /\n<=cap /\w2n top<=w2n l /\
w2n l+24<=w2n data /\w2n data+8*cap<=w2n heap_limit.
Lemma live_vector_layout {F}(s:state 64 F)top l:live_descriptor_vector s top l ->vector_above s top l.
Proof. intros(data & n & cap & W & P & Size & Old & H & B);exists data,n,cap;split;[exact W|repeat split;lia]. Qed.


Theorem updated_descriptor_vector {F}(s z t:state 64 F)top l hp key e value rv:
mapped s ->heap_ptr_at s hp ->w2n l+24<=w2n hp<=w2n heap_limit ->live_descriptor_vector s top l ->
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
let writer:=set_var key rv(set_locals(locals s)z) in
eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->
live_descriptor_vector t top l.
Proof.
intros M H (Low & Limit)(data & n & cap & Words & Pos & Size & Floor & Head & Top) Run.
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Top;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_log_header s z l data hp n cap rv M H Limit Fit Size Words Run)as(-> & New & Span).
set(base:=if n<?cap then data else hp)in *;set(capacity:=if n<?cap then cap else 2*cap)in *.
assert(Layout:0<capacity /\n+1<=capacity /\w2n l+24<=w2n base /\w2n base+8*capacity<=w2n heap_limit).
{ unfold base,capacity;destruct(n<?cap)eqn:Guard;
[apply N.ltb_lt in Guard|apply N.ltb_ge in Guard;specialize(Span eq_refl)];repeat split;lia. }
destruct Layout as(P & N & Header & Bound);intros writer Val Write.
set(slot:=(base+n2w n*n2w 8)%w)in *.
assert(Slot:has_word writer key slot)by(apply bind_same).
destruct(stored_word writer t (Var Local key)e slot value Slot Val Write)as(_ & _ & Other).
assert(Index:w2n slot=w2n base+n*8)by(unfold slot;rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);reflexivity).
exists base,(n+1),capacity;split;[|repeat split;assumption].
destruct New as(B & Len & K);unfold vector_words,gas_cell in *.
split;[|split];rewrite Other;try assumption.
all:intro E;apply(f_equal w2n)in E;rewrite Index,frame_slot_offset in E by(pose proof(w2n_lt heap_limit);lia);lia.
Qed.
End Qz1946.

Module Qz1947.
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
Import Qz450 Qzd4 Qz1 Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qz2e9 Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd22.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd58 Qz54.
Import Qz8f2.
Import Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.

Import Qzd5d Qzd59 Qzd57 Qzc0b Qze97 Qzc0c Qz8d4 Qz6a6 Qz8b7 Qzcc1 Qzcc3 Qzcc2 Qz6f8 Qz8ad Qz5d5 Qze9c Qzefe Qz670 Qzc06.
Import Qzd1f Qzcb0 Qzd20 Qzd21 Qzd23 Qz1653 Qz174e Qzcae Qzef Qz104d Qz1050 Qz13d2 Qzc5b Qzc5f Qz4a Qz378 Qz3ab Qzc5a Qz173 Qze1 Qze0 Qz8c Qz3b8 Qz4f9 Qz4fa Qzfc Qz67 Qz159.
Import Qz150.
Import Qz193e Qz193f Qz18d4 Qz104c Qzfe9 Qz13d1 Qz13d0 Qz1941.
Import Qz51 Qz184.
Import Qz1942 Qz1945 Qz1400 Qz1946 Qz104e Qz105c.
Definition published_live_vector {F}(stable:bool)(s:state 64 F)bo top:=exists l,
leaf_table_slot s bo(list_slot_offset stable)l /\allocated_through(w2n l+24)(globals s) /\live_descriptor_vector s top l.
Theorem first_beacon_live_vectors {F}(start rows b wrapper:state 64 F)bo top:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start receipt_tail rows ->heap_ptr_at rows top ->
FLOOKUP(globals rows)(strlit "bo")=Some(ValWord bo) ->w2n bo+88<=w2n top<=w2n heap_limit ->
reached Qz1e.entry_call start first_system_site b ->reached Qz1e.entry_call start message_wrapper wrapper ->
forall stable,published_live_vector stable b bo top.
Proof.
intros M B Sites Rows Hp Name Range First W stable.
destruct(first_beacon_vector_headers start rows b bo top M Rows Hp Name Range First)
as(logs & rls & Owner & L & R & LS & RS).
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as[Pr Sv].
destruct(initialized_vector_at_first_system stable start wrapper 0 M B Pr Sv W (N.le_0_l _))
as(first & block & l & data & limit & Fst & _ & G & Ptr & Words & Credit & Old & Head & Room & _).
assert(first=b)by(exact(unique_beacon_call_state start first b (proj1 M) Fst First));subst first.
rewrite Owner in G;injection G as <-.
assert(Order:w2n top<=w2n l /\leaf_table_slot b bo(list_slot_offset stable)l).
{ destruct stable;cbn[list_slot_offset vector_offset]in *.
- rewrite(proj2 RS)in Ptr;injection Ptr as <-;auto.
- rewrite(proj2 LS)in Ptr;injection Ptr as <-;auto. }
exists l;split;[exact(proj2 Order)|split].
- destruct Credit as(h & H & Rng);exists h;split;[exact H|lia].
- exists data,0,16;split;[exact Words|];repeat split;lia.
Qed.
End Qz1947.

Module Qz1948.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Theorem published_vector_after_push {F}stable (s z t:state 64 F)bo top pc ls rt rv value:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector stable s bo top ->
Qz81.entry_call s(strlit "lst_push")(receipt_list_args stable)pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(list_slot_name stable)rv(set_locals(locals s)z)in
eval writer(push_store_payload stable)=Some(ValWord value) ->evaluate(pushed_store stable,writer)=(None,t) ->
published_live_vector stable t bo top.
Proof.
intros M Bound Bo (l & (Dom & Ptr) & (hp & Heap & Low & Limit) & Live) Call Run writer Val Write.
destruct(receipt_push_entry stable s pc ls rt (proj1 M) Call)as(actual & Operand & -> & E);rewrite E in Run.
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
pose proof(updated_descriptor_vector s z t top l hp _ _ value rv M Heap (conj Low Limit) Live Run Val Write)as New.
destruct Live as(data & n & cap & (Base & Count & Capacity) & Pos & Size & Header & Head & End).
assert(Fit:16*cap<dimword 64)by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia).
set(cell:=(bo+n2w(list_slot_offset stable))%w).
assert(Small:list_slot_offset stable+8<=88)by(destruct stable;cbn;lia).
assert(Old:w2n cell+8<=w2n top)by(unfold cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Protected:returning_log_slot s l(fun a=>a=cell)).
{ apply(log_slot_from_layout s l data hp n cap _ M Heap Limit Fit Size Base Count Capacity).
- intros Spare a -> [Eq|Eq];apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(change(w2n data+8*cap<=2952790016)in End;change(dimword 64)with 18446744073709551616;lia);lia.
- intros Full Span a -> [(off & In & Eq)|(High & _)];[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot & -> & Other).
destruct(Other cell eq_refl)as(Away & Before).
destruct(stored_word writer t (Var Local(list_slot_name stable))(push_store_payload stable)slot value (bind_same _ _ _) Val Write)as(_ & _ & Kept).
destruct(pushed_list_frontier (log_push_entry s l) z l hp n cap 8 _ M Heap Limit ltac:(lia) Size ltac:(lia) eq_refl eq_refl Count Capacity Run)as(Hend & Gain).
exists l;split;[split|split].
- rewrite(proj1(evaluate_invariants _ _ _ _ Write));change(memaddrs z cell);rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom.
- change(memory t cell=panSem.Word l);rewrite(Kept cell Away);change(memory z cell=panSem.Word l);rewrite Before;exact Ptr.
- destruct(store_keeps_bindings _ _ _ _ Write)as(_ & G);rewrite G;change(allocated_through(w2n l+24)(globals z));eexists;split;[exact Hend|lia].
- exact New.
Qed.
End Qz1948.

Module Qz1949.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Definition raw_log_row :prog 64:=DecCall(list_slot_name false)One(strlit "lst_push")(receipt_list_args false)
(Seq(pushed_store false)log_index_step).
Definition raw_log_loop:=While(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl")))raw_log_row.



Theorem raw_log_row_vector {F}(s t:state 64 F)bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector false s bo top ->evaluate(raw_log_row,s)=(None,t) ->
published_live_vector false t bo top.
Proof.
intros M Bound Bo Live Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz81.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
pose proof(published_vector_after_push false s z mid bo top pc ls rt rv w M Bound Bo Live Enter Call Val Store)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
End Qz1949.

Module Qz194a.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Theorem raw_log_row_separated {F}(s t:state 64 F)bo l (P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_row,s)=(None,t) ->
vector_storage_frame t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo (Dom & Ptr) Live Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz81.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(stored_value _ _ _ _ Store)as(v & Val).
destruct(scalar_load_word _ _ _ Val)as[w ->].
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(pushed_vector_storage_frame s z mid l P (list_slot_name false)(push_store_payload false) rv w M Live Call Val Store)as After.
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->);exact After.
Qed.
Theorem raw_log_loop_separated {F}(s t:state 64 F)bo l (P:footprint):
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->evaluate(raw_log_loop,s)=(None,t) ->
vector_storage_frame t l P /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u /\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\
leaf_table_slot u bo 40 l /\vector_storage_frame u l P /\forall a,P a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Bu & S & V & Old) E;destruct(raw_log_row_separated u z bo l P Mu Bu S V E)as(New & Kept).
split;[exact(mapped_preserved _ _ _ _ E Mu)|split].
+ rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ E);exact Bu.
+ split;[split|split].
* rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
* unfold gas_cell;rewrite Kept by exact Cell;exact(proj2 S).
* exact New.
* intros a A;rewrite Kept by exact A;exact(Old a A).
Qed.
End Qz194a.

Module Qz194b.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Import Qz194a.
Definition receipt_vector_cells (bo stable:word 64):footprint:=fun a=>
a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/exists off,List.In off [0;8;16] /\a=(stable+n2w off)%w.
Definition separated_receipt_vectors {F}(s:state 64 F)bo top:=exists raw stable,
leaf_table_slot s bo 40 raw /\leaf_table_slot s bo 72 stable /\live_descriptor_vector s top stable /\
vector_storage_frame s raw(receipt_vector_cells bo stable).
Theorem raw_loop_preserves_both_vectors {F}(s t:state 64 F)bo top:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->separated_receipt_vectors s bo top ->
evaluate(raw_log_loop,s)=(None,t) ->separated_receipt_vectors t bo top /\published_live_vector true t bo top.
Proof.
intros M Bo (raw & stable & L & R & Live & Sep) Run.
set(P:=receipt_vector_cells bo stable)in *.
assert(A:P(bo+n2w 40)%w)by(left;reflexivity).
assert(B:P(bo+n2w 72)%w)by(right;left;reflexivity).
assert(H:forall off,List.In off [0;8;16] ->P(stable+n2w off)%w)by(intros off Mem;right;right;exists off;auto).
destruct(raw_log_loop_separated s t bo raw P M Bo A L Sep Run)as(New & Kept).
assert(L':leaf_table_slot t bo 40 raw)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 L)|unfold gas_cell;rewrite(Kept _ A);exact(proj2 L)]).
assert(R':leaf_table_slot t bo 72 stable)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 R)|unfold gas_cell;rewrite(Kept _ B);exact(proj2 R)]).
destruct Live as(data & n & cap & (Base & Count & Capacity) & Pos & Size & Old & Head & End).
assert(After:live_descriptor_vector t top stable).
{ exists data,n,cap;split;[|repeat split;assumption].
unfold vector_words,gas_cell;split;[|split];rewrite Kept by(apply H;cbn;auto);assumption. }
split;[exists raw,stable;exact(conj L'(conj R'(conj After New)))|].
exists stable;split;[exact R'|split;[|exact After]].
destruct New as(hp & buf & k & c & Heap & Words & Positive & Fits & Header & (Space & Limit) & Safe).
exists hp;split;[exact Heap|].
destruct(Safe _ (H 16 ltac:(cbn;auto)))as(Last & _).
rewrite frame_slot_offset in Last by(pose proof(w2n_lt data);lia);lia.
Qed.
End Qz194b.

Module Qz194c.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Import Qz194a.
Import Qz194b.
Lemma transport_vector_frame {F}(s t:state 64 F)l P hp:
vector_storage_frame s l P ->heap_ptr_at s hp ->allocated_through(w2n hp)(globals t) ->
(forall off,List.In off [0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w) ->
vector_storage_frame t l P.
Proof.
intros (old & data & n & cap & H & (B & N & C) & Pos & Size & Head & End & Sep) Heap
(last & Hp & Gain & Limit) Keep.
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
exists last,data,n,cap;split;[exact Hp|split].
- unfold vector_words,gas_cell;split;[|split];rewrite Keep by(cbn;auto);assumption.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & Disj);split;[lia|exact Disj].
Qed.
End Qz194c.

Module Qz194d.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Definition raw_push_mark(p:prog 64):=match p with
|DecCall k _ f [panLang.Load One(Op asm.Add[Var Global name;Const off]);Const _] _=>
bool_decide(k=strlit "slot") && bool_decide(f=strlit "lst_push") &&
bool_decide(name=strlit "bo") && bool_decide(off=n2w 40)
|_=>false end.
Definition raw_log_tail:=match receipt_encoding_suffix with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ q)))=>q|_=>Skip end.
Example raw_push_closed:
forallb(excluded_entry raw_push_mark outside_transaction)(functions guestAst)=true /\
excludes_site raw_push_mark outside_transaction raw_log_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma inside_raw_row {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem reached_raw_log_head {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector false s bo top ->reached raw_log_loop s q u ->raw_push_mark q=true ->
published_live_vector false u bo top.
Proof.
intros M Bound Bo Live At Mark;remember(clock s)as fuel;revert s M Bo Live At Heqfuel.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s M Bo Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- rewrite(inside_raw_row (dec_clock s) u q (proj1 M) Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
refine(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M) _ (raw_log_row_vector (dec_clock s) z bo top M Bound Bo Live Run) Next eq_refl);
rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ Run);exact Bo end.
+ exfalso;match goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Definition raw_log_prefix:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq zero_log_index(Seq raw_log_loop raw_log_tail))).
Local Example raw_prefix_shape:receipt_encoding_suffix=raw_log_prefix. Proof. reflexivity. Qed.
Local Opaque raw_log_tail.
Theorem raw_vector_from_suffix_entry {F}(s u:state 64 F)q bo top:
mapped s ->w2n bo+88<=w2n top ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
published_live_vector false s bo top ->reached receipt_encoding_suffix s q u ->raw_push_mark q=true ->
published_live_vector false u bo top.
Proof.
intros M Bound Bo Live At Mark;rewrite raw_prefix_shape in At.
unfold raw_log_prefix in At.
do 2 (destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & st & E & Next)];[subst q;discriminate Mark|];
inversion E;subst;clear E At;rename Next into At).
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(p & st & E & Next)];[subst q;discriminate Mark|];inversion E;subst.
- exfalso;lazymatch type of Next with reached _ ?x _ _=>pose proof(excluded_reach _ _ (proj1 raw_push_closed) zero_log_index x q u (proj1 M) eq_refl Next);congruence end.
- lazymatch goal with W:evaluate(zero_log_index,_)=(None,_) |- _=>destruct(assignment_state _ _ _ _ W)as(newval & _ & Eq);subst end.
destruct(reach_first _ _ _ _ Next)as[(Eq & _)|(p & st & Edge & More)];[subst q;discriminate Mark|];inversion Edge;subst.
+ lazymatch type of More with reached _ ?x _ _=>exact(reached_raw_log_head x u q bo top M Bound Bo Live More Mark)end.
+ exfalso;lazymatch type of Edge with child_run ?p ?x _ ?z=>pose proof(excluded_reach _ _ (proj1 raw_push_closed) raw_log_tail z q u (child_code p x _ z (proj1 M) Edge) (proj2 raw_push_closed) More);congruence end.
Qed.
End Qz194d.

Module Qz194e.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Theorem stable_copy_loop_prior_words {F}(s t:state 64 F)data:
mapped s ->stable_cursor s data ->evaluate(stable_copy_loop,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n data ->memory t a=memory s a.
Proof.
intros M Cursor Run.
set(P:=fun u:state 64 F=>mapped u /\stable_cursor u data /\globals u=globals s /\
forall a,w2n a+8<=w2n data ->memory u a=memory s a).
assert(Init:P s)by(exact(conj M(conj Cursor(conj eq_refl(fun _ _=>eq_refl))))).
enough(Final:P t)by exact(proj2(proj2 Final)).
refine(normal_while_invariant P _ stable_copy_body eq_refl _ _ s t Init Run).
- intros u I;exact I.
- intros u z (Mu & C & G & Old) E;split;[exact(mapped_preserved _ _ _ _ E Mu)|split;[exact(stable_copy_progress u z data Mu C E)|]].
destruct(seq_done _ _ _ _ E)as(mid & Put & Step);destruct(assignment_state _ _ _ _ Step)as(v & _ & ->).
split;[change(globals mid=globals s);rewrite(proj2(store_keeps_bindings _ _ _ _ Put));exact G|].
intros a A;change(memory mid a=memory s a);rewrite <-(Old a A).
destruct C as(i & Ptr & Ix & Bound).
refine(store_above u mid _ _ (data+n2w(i*8))%w (w2n data) Mu (log_index_value u _ data i Ptr Ix) _ Put a ltac:(lia)).
rewrite frame_slot_offset by exact Bound;lia.
Qed.
Import Qzfea Qzfeb Qz1d0.
Theorem stable_copy_after_factory {F}(s z len zero t:state 64 F)hp ls rv read:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in
evaluate(stable_length_write,writer)=(None,len) ->eval len stable_ptr_read=Some read ->
evaluate(zero_log_index,set_var(strlit "stable_lp")read len)=(None,zero) ->
evaluate(stable_copy_loop,zero)=(None,t) ->
allocated_through(w2n hp)(globals t) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Limit Run.
destruct(heap_list_vector_storage (set_locals ls(dec_clock s)) z hp rv (proj1 M) H Limit Run)
as(esz & cap & Width & Count & Stop & Span & -> & Header & Base & Eight & Sixteen).
set(data:=heap_next hp(n2w 24))in *;intros writer Put Read Zero Loop.
assert(Mz:mapped z)by(exact(mapped_preserved _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(mapped_preserved _ _ _ _ Put Mz)).
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply increment_eval;apply bind_same).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite frame_slot_offset by(pose proof(w2n_lt data);lia);reflexivity).
assert(Away:=store_above writer len _ _ _ (w2n hp+8) Mz Addr ltac:(lia) Put).
assert(L:has_word len(strlit "stable_logs")hp)by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));apply bind_same).
assert(B:gas_cell len hp 0=panSem.Word data).
{ unfold gas_cell;rewrite Away;[exact Base|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(list_field_value len _ hp 0 data read L B Read)as ->.
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in *.
assert(Cursor:stable_cursor en data)by(exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]).
destruct(stable_copy_loop_prior_words en t data Ml Cursor Loop)as(G & Old).
split.
- rewrite G;change(allocated_through(w2n hp)(globals len));rewrite(proj2(store_keeps_bindings _ _ _ _ Put)).
exists(heap_next data(esz*cap)%w);split;[exact Stop|lia].
- intros a A;rewrite Old by lia;change(memory len a=memory s a);rewrite Away by lia.
exact(fresh_list_keeps_cell (set_locals ls(dec_clock s)) z hp _ a M H Limit A Run).
Qed.
End Qz194e.

Module Qz194f.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.

Import Qz194e Qz194d Qz55 Qz4f9.
Definition stable_push_mark(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "rl") && bool_decide(f=strlit "lst_push")
|_=>false end.
Definition stable_push_rest:=match raw_log_tail with
|Dec _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ tail)))))))=>tail
|_=>Skip end.
Definition stable_cap_guard:prog 64:=If(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))
(Assign Local(strlit "stable_log_cap")(Const(n2w 1)))Skip.
Definition stable_site:=DecCall(list_slot_name true)One(strlit "lst_push")(receipt_list_args true)stable_push_rest.
Definition stable_factory_tail:=Seq stable_length_write(Dec(strlit "stable_lp")One stable_ptr_read(Seq zero_log_index(Seq stable_copy_loop stable_site))).
Definition stable_factory_args:list(exp 64):=[Const(n2w 8);Var Local(strlit "stable_log_cap")].
Definition stable_factory:=DecCall(strlit "stable_logs")One(strlit "lst_new")stable_factory_args stable_factory_tail.
Definition stable_tail_shape:=Dec(strlit "stable_log_cap")One(Var Local(strlit "nl"))(Seq stable_cap_guard stable_factory).
Local Example tail_shape:raw_log_tail=stable_tail_shape.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:
forallb(excluded_entry stable_push_mark outside_transaction)(functions guestAst)=true /\
excludes_site stable_push_mark outside_transaction stable_push_rest=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque stable_push_rest.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_site s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply excluded_body;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Local Ltac first_edge Path Edge Tail Mark :=
let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(p & v & Edge & Tail)];[rewrite <-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark :=
lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;
let Off:=fresh in assert(Off:excludes_site stable_push_mark outside_transaction p=true)by reflexivity;
pose proof(excluded_reach _ _ (proj1 exclude_stable_push) p s q t C Off Path);congruence end.
Theorem stable_push_after_copy {F}(s u:state 64 F)q hp:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reached raw_log_tail s q u ->stable_push_mark q=true ->
allocated_through(w2n hp)(globals u) /\forall a,w2n a+8<=w2n hp ->memory u a=memory s a.
Proof.
intros M H Limit At Mark;rewrite tail_shape in At;unfold stable_tail_shape in At.
first_edge At E1 P1 Mark.
first_edge P1 E2 P2 Mark;[dead_stable P2 (proj1 M) Mark|].
match goal with Run:evaluate(stable_cap_guard,?x)=(None,?y) |- _=>
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) stable_cap_guard eq_refl x y None (proj1 M) Run)as Keep;
change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;
assert(My:mapped y)by(exact(mapped_preserved _ _ _ _ Run M));
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite G;exact H)end.
unfold stable_factory in P2;first_edge P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>
assert(Off:excludes_site stable_push_mark outside_transaction body=true)by(eapply excluded_body;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);
pose proof(excluded_reach _ _ (proj1 exclude_stable_push) body x q u (child_code _ _ _ _ (proj1 My) E3) Off P3);congruence end.
- match goal with Ent:Qz81.entry_call ?y (strlit "lst_new") _ ?body _ _ |- _=>
destruct Ent as(vs & _ & L & _);assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity);
pose proof(mapped_body y _ _ _ _ _ _ _ _ (proj1 My) Fn L)as -> end.
assert(C3:=child_code _ _ _ _ (proj1 My) E3).
unfold stable_factory_tail in P3;first_edge P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=child_code _ _ _ _ C3 E4).
first_edge P4 E5 P5 Mark.
assert(C5:=child_code _ _ _ _ C4 E5).
first_edge P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=child_code _ _ _ _ C5 E6).
first_edge P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _ (child_code _ _ _ _ C6 E7) P7 Mark).
match goal with R:evaluate(function_body guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),
S:evaluate(stable_length_write,_)=(None,?st), V:eval ?st stable_ptr_read=Some ?read,
Z:evaluate(zero_log_index,_)=(None,?zero), Loop:evaluate(stable_copy_loop,?zero)=(None,?last) |- _=>
destruct(stable_copy_after_factory y z st zero last hp ls rv read My Hy Limit R S V Z Loop)as(Credit & W);
split;[exact Credit|intros a A;rewrite(W a A),Mem;reflexivity] end.
Qed.
End Qz194f.

Module Qz1950.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Import Qz194a.
Import Qz194b.
Definition receipt_vector_storage {F}(s:state 64 F)bo top:=
published_live_vector false s bo top /\separated_receipt_vectors s bo top.
Definition receipt_header_cells (bo raw stable:word 64):footprint:=fun a=>
receipt_vector_cells bo stable a \/exists off,List.In off [0;8;16] /\a=(raw+n2w off)%w.
Lemma raw_vector_from_storage {F}(s:state 64 F)bo top raw P:
leaf_table_slot s bo 40 raw ->w2n top<=w2n raw ->vector_storage_frame s raw P ->
published_live_vector false s bo top.
Proof.
intros LS Old (hp & data & n & cap & Heap & Words & Pos & Size & Head & End & Sep).
exists raw;split;[exact LS|split;[exists hp;split;[exact Heap|lia]|]].
exists data,n,cap;split;[exact Words|repeat split;lia].
Qed.
Theorem transfer_receipt_vector_storage {F}(s t:state 64 F)bo top hp:
receipt_vector_storage s bo top ->heap_ptr_at s hp ->allocated_through(w2n hp)(globals t) ->
memaddrs t=memaddrs s ->
(forall raw stable,leaf_table_slot s bo 40 raw ->leaf_table_slot s bo 72 stable ->
forall a,receipt_header_cells bo raw stable a ->memory t a=memory s a) ->
receipt_vector_storage t bo top.
Proof.
intros ((p & PSlot & _ & d & k & c & _ & _ & _ & Floor & _) &
(raw & stable & L & R & Live & (old & data & n & cap & Heap & Words & Pos & Size & Head & End & Sep))) H
(last & Hp & Gain & Limit) Domain Frame.
assert(raw=p)by(pose proof(proj2 PSlot)as A;change(gas_cell s bo 40=panSem.Word p)in A;rewrite(proj2 L)in A;now injection A);subst p.
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
specialize(Frame raw stable L R).
assert(B40:receipt_header_cells bo raw stable(bo+n2w 40)%w)by(left;left;reflexivity).
assert(B72:receipt_header_cells bo raw stable(bo+n2w 72)%w)by(left;right;left;reflexivity).
assert(L':leaf_table_slot t bo 40 raw)by(split;[rewrite Domain;exact(proj1 L)|unfold gas_cell;rewrite(Frame _ B40);exact(proj2 L)]).
assert(R':leaf_table_slot t bo 72 stable)by(split;[rewrite Domain;exact(proj1 R)|unfold gas_cell;rewrite(Frame _ B72);exact(proj2 R)]).
assert(Headers:forall l buf num capacity,(l=raw \/l=stable) -> vector_words s l buf num capacity ->vector_words t l buf num capacity).
{ intros l buf num capacity Which (B & N & C).
assert(Keep:forall off,List.In off [0;8;16] ->memory t(l+n2w off)%w=memory s(l+n2w off)%w).
{ intros off Mem;apply Frame;destruct Which as[->| ->];[right|left;right;right];exists off;auto. }
unfold vector_words,gas_cell;split;[|split];rewrite Keep by(cbn;auto);assumption. }
assert(Raw:vector_storage_frame t raw(receipt_vector_cells bo stable)).
{ exists last,data,n,cap;split;[exact Hp|split;[apply Headers;auto|]].
split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old & D);split;[lia|exact D]. }
split;[exact(raw_vector_from_storage t bo top raw _ L' Floor Raw)|].
exists raw,stable;split;[exact L'|split;[exact R'|split;[|exact Raw]]].
destruct Live as(buf & num & capacity & W & Rest);exists buf,num,capacity;split;[apply Headers;auto|exact Rest].
Qed.
Lemma receipt_header_cells_range {F}(s:state 64 F)bo top hp raw stable:
receipt_vector_storage s bo top ->heap_ptr_at s hp ->leaf_table_slot s bo 40 raw ->leaf_table_slot s bo 72 stable ->
forall a,receipt_header_cells bo raw stable a ->
(exists off,List.In off [40;72] /\a=(bo+n2w off)%w) \/ (w2n top<=w2n a /\w2n a+8<=w2n hp).
Proof.
intros ((pub & Ptr & _ & d & k & c & _ & _ & _ & Floor & _) &
(r & l & RR & RL & Live & (old & data & n & cap & H & Words & Pos & Size & Head & End & Sep))) Heap L R.
assert(E1:r=raw)by(pose proof(proj2 RR)as A;rewrite(proj2 L)in A;now injection A);subst r.
assert(E2:l=stable)by(pose proof(proj2 RL)as A;rewrite(proj2 R)in A;now injection A);subst l.
assert(E3:pub=raw)by(pose proof(proj2 Ptr)as A;change(gas_cell s bo 40=panSem.Word pub)in A;rewrite(proj2 L)in A;now injection A);subst pub.
unfold heap_ptr_at in H,Heap;rewrite H in Heap;injection Heap as <-.
destruct Live as(sd & sn & sc & SW & SP & SS & StableOld & SH & SE).
assert(Member:receipt_vector_cells bo stable(stable+n2w 16)%w)by(right;right;exists 16;split;[cbn;auto|reflexivity]).
destruct(Sep _ Member)as(StableEnd & _);rewrite frame_slot_offset in StableEnd by(pose proof(w2n_lt sd);lia).
intros a [[->|[->|(off & In & ->)]]|(off & In & ->)].
- left;exists 40;split;[cbn;auto|reflexivity].
- left;exists 72;split;[cbn;auto|reflexivity].
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia.
- right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia.
Qed.
End Qz1950.

Module Qz1951.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a Qz378.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Import Qz194b Qz194c.
Import Qz194d Qz194f.
Import Qz1950 Qz10cb Qzc54 Qz2db Qz31a Qz2f2 Qz615.
Import Qz175 Qz1c6.
Import Qz190e Qz5f3 Qz8f Qz6e3.
Lemma returned_tail_with_frame {F} mark p target:returned_tail mark p=Some target ->
forall root(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u /\ evaluate(target,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
induction p;intros Check root start st fin ret Path Run;
cbn[returned_tail]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;
try solve[injection Check as <-;exists st,fin;auto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v & last & _ & _ & R & E & ->).
exact(IHp Check _ _ _ _ _ R E).
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qz8f.seq_return_after p1 p2 st fin ret (fun x y v E=>byte_flow_sound p1 Fall x y _ E) Run)as(mid & A & B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs & b & ls & rt & val & z & last & _ & _ & _ & _ & R & E & ->).
exact(IHp Check _ _ _ _ _ R E).
Qed.
End Qz1951.

Module Qz1952.
Import Qz31e Qz2ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ba Qz18c0 Qz172e Qz18bd Qz3dc Qz1e Qze1 Qz81 Qz1010 Qz18b6 Qz32a Qz8b3 Qz17c Qze3 Qz123d Qz18 Qz3 Qz5 Qzde.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.




Import Qz172f Qz18bf Qz18be.
Lemma emitter_append_live input ctxt s0 k en x q args ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1e.entry_call start emitter en ->
frame_record ev ->fresh_logs_above en ev a ->scratchStart<=w2n a ->
reached emitter en q x ->calls_here q(strlit "log_append")args ->fresh_logs_above x ev a.
Proof.
intros D start C Entered Fr Fresh Low At Here;pose proof(path_code _ _ C _ _ Entered)as Ce.
destruct(reached_emit_before_append en x q args Ce At Here)as(test & Before & MarkTest).
apply(fresh_log_fields_memory_frame en x ev a Fr Fresh);intros cell Above.
destruct(reached_emitter_payload_prefix input ctxt s0 k en test x cell D C Entered ltac:(lia) Before MarkTest)
as(st & log & Start & Path & Named & Fits & Prefix).
pose proof(path_code _ _ C _ _ Start)as Code.
pose proof(emitter_payload_append_is_plain st x test Code Path MarkTest)as Append.
rewrite(ProofBatch0076.Qz18c0.emit_suffix_prefix_keeps_cell input ctxt s0 k Qz1e.entry_call start st log cell test x D
(reached_root _ _) Start Code Named Fits ltac:(lia) Path Append),Prefix;reflexivity.
Qed.

Theorem emitter_first_append_layout input ctxt s0 k p en ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1e.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->fresh_logs_above en ev a ->
scratchStart<=w2n a ->
first_append_layout en.
Proof.
intros D start C Root To Ev Fr Fresh Low q x args b ls rt At Here Enter.
pose proof(reached_trans _ _ _ _ _ _ To(lreach_reached _ _ _ _ At))as Site.
pose proof(path_code _ _ C _ _ Root)as Cp;pose proof(path_code _ _ Cp _ _ Site)as Cx.
assert(AtEmitter:=lreach_reached _ _ _ _ At).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Entered.
pose proof(path_code _ _ C _ _ Entered)as Ce.
pose proof(emitter_append_live input ctxt s0 k en x q args ev a D C Entered Fr Fresh Low AtEmitter Here)as Live.
destruct Live as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
pose proof(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) Site))as Key.
assert(Mark:mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite site_list in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx Enter decl eq_refl eq_refl)as(w & -> & Read & E).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx Enter decl eq_refl eq_refl)as(log & _ & _ & Log).
exists ev,log,l,data;repeat split;try assumption;lia.
Qed.

Import Qz3de Qzf0d Qz15bf Qz15be Qz23.
Local Example system_word:declared_word(strlit "vm_system_address")false guestAst=true.
Proof. vm_compute;reflexivity. Qed.



Theorem initialized_emitter_log input ctxt s0 k p en t ev a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word64->Prop) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
reached Qz1e.entry_call start prologue p ->reached prologue p emitter en ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->fresh_logs_above en ev a ->
scratchStart<=w2n a ->
reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall w,watch w ->w2n w+8<=w2n packet) ->
evaluate(emitter,en)=(Some(panSem.Return ret),t) ->reg t /\forall w,watch w ->memory t w=memory en w.
Proof.
intros D start reg Root To Ev Fr Fresh Low Init Own Room Before Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as At.
refine(registered_transfer_log en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes watch ret (path_mapped _ _ _ _ M At) Init Own Room Before _ _ Run).
- apply(reached_global_word _ _ _ _ _ At);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) D system_word).
- exact(emitter_first_append_layout input ctxt s0 k p en ev a D (proj1 M) Root To Ev Fr Fresh Low).
Qed.
End Qz1952.

Module Qz1953.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1e Qz5 Qz18 Qz81 Qz1a9 Qz6f8 Qz8ad Qz5f7 Qz63 Qz318 Qz459 Qz454 Qz2ef Qz44a Qz3 Qz31e.
Open Scope N_scope.
Definition append_arena_observer(p:prog 64):=match p with
|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")
|_=>false end.
End Qz1953.

Module Qz1954.
Import Qz31e Qz2ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ba Qz18c0 Qz172e Qz18bd Qz3dc Qz1e Qze1 Qz81 Qz1010 Qz18b6 Qz32a Qz8b3 Qz17c Qze3 Qz123d Qz18 Qz3 Qz5 Qzde.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Definition mark(q:prog 64):=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Example site_list:collect_sites mark emitter=
[Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")]].
Proof. reflexivity. Qed.
Local Example decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.




Import Qz172f Qz18bf Qz18be.
Import Qz1952.

(* Every scratch cell is unchanged from the emitter entry to its log_append site. *)
Lemma emitter_prefix_scratch input ctxt s0 k en x q args a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached Qz1e.entry_call start emitter en ->scratchStart<=w2n a ->
reached emitter en q x ->calls_here q(strlit "log_append")args ->memory x a=memory en a.
Proof.
intros D start C Entered Low At Here;pose proof(path_code _ _ C _ _ Entered)as Ce.
destruct(reached_emit_before_append en x q args Ce At Here)as(test & Before & MarkTest).
destruct(reached_emitter_payload_prefix input ctxt s0 k en test x a D C Entered Low Before MarkTest)
as(st & log & Start & Path & Named & Fits & Prefix).
pose proof(path_code _ _ C _ _ Start)as Code.
pose proof(emitter_payload_append_is_plain st x test Code Path MarkTest)as Append.
rewrite(ProofBatch0076.Qz18c0.emit_suffix_prefix_keeps_cell input ctxt s0 k Qz1e.entry_call start st log a test x D
(reached_root _ _) Start Code Named Fits ltac:(lia) Path Append),Prefix;reflexivity.
Qed.
End Qz1954.

Module Qz1955.
Import Qz1277.
Import Qz31e Qz2ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ba Qz18c0 Qz172e Qz18bd Qz3dc Qz1e Qze1 Qz81 Qz1010 Qz18b6 Qz32a Qz8b3 Qz17c Qze3 Qz123d Qz18 Qz3 Qz5 Qzde.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz18ca Qz6e3 Qz1951 Qz190e Qz4f5 Qz82 Qz55 Qz101f Qz67 Qz54 Qz8f Qz1c6 Qz18d Qzc Qz10 Qz1318 Qz8b1 Qz172e Qz1952 Qz318 Qz3ae Qz3ad Qz319 Qz2db Qz5be Qz1269 Qz7c1 Qz3ab Qz18b5 Qz1953.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma emitter_return_append_mg {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory_globals t=memory_globals en \/exists x body ls rt v z,reached emitter en log_site x /\
Qz81.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory_globals t=memory_globals z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root emitter en) Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls sh Look (set_locals ls(dec_clock en)) z _ (proj1 M) Reader)as Read.
destruct(seq_some _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[function_body guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact Read.
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(returned_tail_with_frame _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(returning_sequence log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply return_zero_state in End;subst fin.
destruct(source_work_total statement_steps log_site x)as(cost & Work).
destruct(discard_returned_grade _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|change(memory_globals last=memory_globals z');exact(f_equal memory_globals Back)]].
Qed.

Import Qz4a Qzd4 Qz1 Qz159 Qz4f Qz3e4.
Local Example heap_checks:forallb(excluded_entry append_arena_observer writer_family)(functions guestAst)=true /\
check_marks [] emitter=true /\writes_other_heap emitter=true /\excludes_site mem_init_mark after_memory_init emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qz1954 Qz1376 Qz18a0 Qz1370 Qz136c Qz18 Qz1952 Qz3ab.
(* The transfer-log emitter keeps a scratch-resident full packet of the active frame. *)
Theorem emitter_keeps_packet input ctxt s0 k en t ev rec hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- pose proof(f_equal fst Same:memory t=memory en)as Mem;pose proof(f_equal snd Same:globals t=globals en)as Gl.
apply(full_packet_frame en t ev rec Pk(mapped_addrs en t Me(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
pose proof(full_log_append(set_locals ls(dec_clock x)) z ev rec entry h v Px Mx Fr Ptr (proj2 Bound) Name Log Ex)as Pz.
pose proof(f_equal fst Same:memory t=memory z)as Mem;pose proof(f_equal snd Same:globals t=globals z)as Gl.
apply(full_packet_frame z t ev rec Pz(mapped_addrs z t(mapped_preserved _ _ _ _ Ex Mx)(mapped_preserved _ _ _ _ Run Me))).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a _;rewrite Mem;reflexivity.
Qed.

Import Qz1368 Qz1350 Qz134e Qz378 Qz136f Qz4a Qzd4 Qz1369 Qz1279 Qz1044.
(* log_append keeps the operand bank fields ev+8 and ev+232 of a frame with a full packet. *)
Lemma log_append_keeps_bank_fields {F}(s t:state 64 F) ev rec entry cursor rv i:
full_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->(i=8 \/i=88 \/i=232) ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) M Fr Hp Lim E Log I Run.
set(P:=fun a=>deletion_log_cells s tab ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a [[->|[->|B]]|[->| ->]];try(right;rewrite Off by lia;lia).
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
assert(OwnP:owned_merge_log s ev P).
{ destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x [D|[->| ->]] W;[exact(Disj x D W)| |];
destruct W as[(j & J & E2)|(Lo & Hi)];
try(apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Off in E2 by lia;rewrite frame_slot_offset in E2 by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Off in Lo,Hi by lia;lia. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;left;reflexivity) OwnP E Log Run)as(_ & Keep).
destruct I as[->|[->| ->]];apply Keep;[right;left;reflexivity|left;left;reflexivity|right;right;reflexivity].
Qed.

Theorem emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp rv i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->(i=8 \/i=88 \/i=232) ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t(ev+n2w i)%w=memory en(ev+n2w i)%w.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr I Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n(ev+n2w i)%w)by(rewrite frame_slot_offset by(destruct I as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia).
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros a A;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args a D(proj1 M)Enter(Scr a A)At(conj eq_refl eq_refl)). }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(log_append_keeps_bank_fields(set_locals ls(dec_clock x)) z ev rec entry h v i Px Mx Fr Ptr (proj2 Bound) Name Log I Ex).
exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.

Import Qz136c.
(* log_append keeps the deletion cells (with both handles) of a frame with a full packet. *)
Lemma log_append_keeps_dl {F}(s t:state 64 F) ev rec entry cursor rv tab a:
full_packet s ev rec ->gas_cell s ev 136=panSem.Word tab ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->deletion_log_cells s tab ev a ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab0 & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) T M Fr Hp Lim E Log A Run.
rewrite T in P136;injection P136 as <-.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall b,deletion_log_cells s tab ev b ->w2n b+8<=w2n cursor \/scratchStart<=w2n b).
{ intros b [->|[->|B]];try(right;rewrite Off by lia;lia).
destruct(deletion_log_band s ev cursor tab keys nodes ord cap size stride Hp R Order b B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(append_scratch_protected s t ev entry cursor rv (deletion_log_cells s tab ev) M Fr Hp Lim Band ltac:(left;reflexivity) Own E Log Run)as(_ & Keep).
exact(Keep a A).
Qed.

Theorem emitter_keeps_dl input ctxt s0 k en t ev rec hp rv tab a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->
gas_cell en ev 136=panSem.Word tab ->deletion_log_cells en tab ev a ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr T A Run.
assert(Own:forall b,deletion_log_cells en tab ev b ->owned_packet_cell en ev b)by(intros b B;left;exists tab;split;[exact T|exact B]).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Pre:forall c,owned_packet_cell en ev c ->memory x c=memory en c)
by(intros c C;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args c D(proj1 M)Enter(Scr c C)At(conj eq_refl eq_refl))).
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- exact Pre. }
assert(Tx:gas_cell x ev 136=panSem.Word tab)by(unfold gas_cell in *;rewrite(Pre _(Own _(or_intror(or_introl eq_refl))));exact T).
assert(Room:w2n tab+88<=dimword 64).
{ destruct Pk as(tab0 & keys & nodes & ord & cap & size & stride & P136 & _ & Order & _).
rewrite T in P136;injection P136 as <-;pose proof Order as(_ & _ & _ & _ & Top);pose proof(w2n_lt ev);lia. }
pose proof(proj2(deletion_cells_transfer en x tab ev Room(fun c B=>Pre c(Own c(or_intror(or_intror B))))a)A)as Ax.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(log_append_keeps_dl(set_locals ls(dec_clock x)) z ev rec entry h v tab a Px Tx Mx Fr Ptr (proj2 Bound) Name Log Ax Ex).
exact(Pre a(Own a A)).
Qed.
End Qz1955.

Module Qz1956.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1646 Qz319 Qz2db Qz5be Qz7c1 Qz81 Qz318 Qz1218 Qz3ab Qz473 Qz18.
Open Scope N_scope.
Local Opaque evaluate.

Local Example writer_heap_checks:
(check_marks [] (bodyof(strlit "move_ether"))=true /\writes_other_heap (bodyof(strlit "move_ether"))=true /\
excludes_site mem_init_mark after_memory_init (bodyof(strlit "move_ether"))=true) /\
(check_marks [] (bodyof(strlit "run_precompile"))=true /\writes_other_heap (bodyof(strlit "run_precompile"))=true /\
excludes_site mem_init_mark after_memory_init (bodyof(strlit "run_precompile"))=true) /\
(check_marks [] (bodyof(strlit "emit_transfer_log"))=true /\writes_other_heap (bodyof(strlit "emit_transfer_log"))=true /\
excludes_site mem_init_mark after_memory_init (bodyof(strlit "emit_transfer_log"))=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma finish_resumes (r:option(result 64)):finish_or_error r ->heap_resumes r.
Proof. destruct r as[[| | | | |tag ex|evt]|];cbn;tauto. Qed.

(* Each prologue writer call keeps the heap floor. *)
Theorem prologue_writer_heap_floor {F}(u t:state 64 F) f args body ls rt r low:
code u=guest_table ->(f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log") ->
Qz81.entry_call u f args body ls rt ->allocated_through low(globals u) ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->allocated_through low(globals t).
Proof.
intros C Name Entry Init Run Flow.
rewrite(entry_body u f args body ls rt C Entry)in Run.
destruct writer_heap_checks as((M1 & W1 & X1) & (M2 & W2 & X2) & (M3 & W3 & X3)).
destruct Name as[->|[->| ->]];
[exact(resuming_marked_heap_floor _ (set_locals ls(dec_clock u)) t low r C M1 W1 X1 Init Run(finish_resumes r Flow))
|exact(resuming_marked_heap_floor _ (set_locals ls(dec_clock u)) t low r C M2 W2 X2 Init Run(finish_resumes r Flow))
|exact(resuming_marked_heap_floor _ (set_locals ls(dec_clock u)) t low r C M3 W3 X3 Init Run(finish_resumes r Flow))].
Qed.
End Qz1956.

Module Qz1957.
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




Import Qz189e.
Definition unplaced_iteration {F}(s t:state 64 F) k:=
cleanup_step s t k \/exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\extended_bank_byte(w2n b)=false.

Lemma placed_step_observations {F}(s t:state 64 F) ev rec k:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
unplaced_iteration s t k \/(executing_stack_state t ev rec /\observed_equal s t ev rec).
Proof.
intros M Fr Gap Live (hp & fp & sp & (Hp & _) & _ & Hi & _) Run Work.
destruct(frame_iteration_split s t k (proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[left;now left|].
destruct(extended_bank_byte(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=frame_call_state(before_selection s)pc)in *.
destruct(extended_bank_byte_frame en u ev rec hp (w2n b) C Fetch M Fr (executing_stack_floor s ev rec Live) Gap Hp Hi Live Call)as(Next & Keep).
right;split;[exact(executing_stack_data u t ev rec (f_equal (@memory_globals _) End) Next)|].
intros a W;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Keep a W).
Qed.
End Qz1957.

Module Qz1958.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Open Scope N_scope.
Definition parked_bank (m:repair_memory)(ev rec:word 64) tail:=
suspended_bank_check m ev rec tail && (scratchStart<=?w2n(load_table m ev 8)).
Fixpoint parked_banks (m:repair_memory)(fs:list(word 64*word 64)):bool:=
match fs with []=>true |(ev,rec)::tail=>parked_bank m ev rec tail && parked_banks m tail end.

Lemma nested_ancestor_frames root stack fs:
nested_frames root stack fs ->match fs with []=>False |(ev,rec)::tail=>
forall p r,List.In (p,r)tail ->w2n ev+280<=w2n p /\frame_record p end.
Proof.
intros N;induction N as[ev rec F G|root stack p r tail ev rec N IH Fr Below Gap];[intros q u []|].
destruct(nested_frame_geometry _ _ _ N)as((Fp & Sep & _) & _).
intros q u [Eq|In];[injection Eq as <- <-;split;[lia|exact Fp]|].
destruct(IH q u In)as(High & Fq);split;[lia|exact Fq].
Qed.

Lemma parked_banks_transfer m m' fs:
(forall p r,List.In(p,r)fs ->forall i,List.In i [8;16;232] ->load_table m' p i=load_table m p i) ->
parked_banks m' fs=parked_banks m fs.
Proof.
induction fs as[|[p r]tail IH];[reflexivity|intros Same;cbn [parked_banks]].
assert(H:forall i,List.In i [8;16;232] ->load_table m' p i=load_table m p i)by(intros;apply(Same p r);cbn;auto).
unfold parked_bank,suspended_bank_check;rewrite !H by(cbn;auto);rewrite IH;[reflexivity|].
intros u v In;apply(Same u v);now right.
Qed.

Lemma parked_banks_observed {F}(s t:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t) tail=parked_banks(memory s)tail.
Proof.
intros Nest Keep;apply parked_banks_transfer;intros p r In i I.
destruct(nested_ancestor_frames _ _ _ Nest p r In)as(High & _ & End & _).
change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
assert(A:w2n(p+n2w i)%w=w2n p+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
unfold load_table;rewrite Keep;[reflexivity|lia].
Qed.




Import Qz1890 Qze93.
Lemma park_active_bank {F}(s:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->placed_stack s ev ->bank_excludes_record s ev rec ->
parent_push_fits s ev ->parked_bank(memory s)ev rec tail=true.
Proof.
intros Nest (b & h & c & fp & top & B & H & C & Size & Lim & Floor & Gap & Stack)
(base & cap & top' & B' & C' & T & Order & Side) Space.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-.
unfold parent_push_fits,cell_nat in Space;rewrite H,C in Space;cbn in Space.
destruct(active_bank_from_fields s root stack ev rec tail b h c top' Nest B H C Gap Side Size Lim Order)as(_ & _ & Paid).
unfold parked_bank;apply Bool.andb_true_iff;split;[exact(Paid(proj1 Space))|].
apply N.leb_le;change(scratchStart<=w2n(theWord(gas_cell s ev 8)));rewrite B;exact Floor.
Qed.
Lemma parked_banks_above {F}(s t:state 64 F) root stack ev rec tail floor:
nested_frames root stack ((ev,rec)::tail) ->floor<=w2n ev ->(forall a,floor<=w2n a ->memory t a=memory s a) ->
parked_banks(memory t)((ev,rec)::tail)=parked_banks(memory s)((ev,rec)::tail).
Proof.
intros Nest Low Keep;apply parked_banks_transfer;intros p r In i I.
assert(High:floor<=w2n p /\frame_record p).
{ destruct In as[Eq|In];[injection Eq as <- <-;split;[exact Low|exact(proj1(proj1(nested_frame_geometry _ _ _ Nest)))]|].
destruct(nested_ancestor_frames _ _ _ Nest p r In);split;[lia|assumption]. }
destruct High as(High & _ & End & _);change(w2n p+280<=2965299200)in End;assert(i<=232)by(cbn[List.In]in I;intuition lia).
unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1958.

Module Qz1959.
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
Definition banked_launch_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack ((ev,rec)::tail) /\
spill_chain s ev rec ((ev,rec)::tail) /\launch_chain start s root rec stack /\parked_banks(memory s)tail=true.
Lemma banked_head_allocated {F}(start s:state 64 F):banked_launch_head start s ->allocated_launch_head start s.
Proof. intros(ev & rec & tail & root & stack & S & N & C & L & _);exists ev,rec,tail,root,stack;auto. Qed.

Lemma singleton_banked {F}(start s:state 64 F):root_structure s ->allocated_launch_head start s ->banked_launch_head start s.
Proof.
intros(p & r & E & R & Tag)(ev & rec & tail & root & stack & S & Nest & Ch & Launch).
destruct(proj1 S)as(Ev & Cur & _);unfold active_child in Ev;rewrite E in Ev;injection Ev as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s p r _ Ch _ (spill_root s p r Tag))as Eq;injection Eq as ->.
exists p,r,[],root,stack;auto 7.
Qed.

Lemma banked_tick {F}(start s:state 64 F):banked_launch_head start s ->banked_launch_head start(dec_clock s).
Proof.
intros(ev & rec & tail & root & stack & Live & Nest & Spill & L & Banks).
destruct(preserve_driver_chains start s (dec_clock s) root stack ev rec tail Nest Spill L
ltac:(change(clock s-1<=clock s);lia) ltac:(intros;reflexivity))as(Sp & La).
exists ev,rec,tail,root,stack;split;[exact Live|auto].
Qed.

Theorem placed_step_keeps_banks {F}(start s t:state 64 F) k:
mapped s ->banked_launch_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
(unplaced_iteration s t k ->banked_launch_head start t) ->banked_launch_head start t.
Proof.
intros M (ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks) Arena Run Work Rest.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch (evaluate_clock _ _ _ _ Run) Keep)as(Sp & La).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(parked_banks_observed s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Keep;split;[now right|];intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec,tail,root,stack;auto 7.
Qed.

Lemma child_has_parked_bank {F}(start s:state 64 F) child rec parent prev tail:
banked_launch_head start s ->current_chain s child rec ((parent,prev)::tail) ->
parked_bank(memory s)parent prev tail=true.
Proof.
intros(ev & r & older & root & stack & Live & Nest & Spill & Launch & Banks)(E & R & C).
destruct(proj1 Live)as(V & Cur & _);unfold active_child in V;rewrite E in V;injection V as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s child rec _ Spill _ C)as Eq;injection Eq as ->;apply Bool.andb_true_iff in Banks;exact(proj1 Banks).
Qed.

Definition banked_prefixes {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
forall head x,reached Qz1e.entry_call start driver head ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->banked_launch_head start x.

Lemma banked_allocated_prefixes {F}(start:state 64 F):banked_prefixes start ->allocated_driver_prefixes start.
Proof. intros All lower U P head pre At Prefix On Cut;exact(banked_head_allocated start pre(All lower U P head pre At Prefix On Cut)). Qed.
End Qz1959.

Module Qz195a.
Import Qz8ad.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz5d5 Qz1873 Qz89d Qz1874 Qz6f9 Qz6f8 Qz81 Qze1 Qze3 Qz63 Qz23 Qz450 Qz1b4 Qz1b3 Qz2e5 Qzf46 Qz2e2 Qzf4a Qz325 Qzf4f Qz465 Qz46d Qzf50 Qzf42 Qzf3d Qz3b7 Qz4ff Qz330 Qz316 Qz466 Qz469 Qz54 Qz18 Qz2ac Qz5 Qz3 Qz3b8 Qz3e4 Qz323 Qz1da Qz31b Qz463 Qzd4 Qz1 Qz8c Qz8b1 Qzf Qz55 Qz17c Qz3e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import Qz6e0 Qz2e0 Qzde Qz6f5 Qz4a Qz2c2 Qz4f Qz1877 Qz187d Qz630 Qz3de Qz1880 Qze5c Qz1870 Qz321 Qz323 Qz6f9 Qz1732 Qz8b4.
Import Qz1881 Qz1374 Qz3d2.
(* The safety of a saved pair belongs to the allocation that captured it.
   After a pop only the resumed parent's three cells have to survive. *)
Lemma executing_launch_words {F}(start s:state 64 F) lower rec:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->lower<=clock s ->
launched_record start s rec ->saved_words_check(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true.
Proof.
intros M Base U P Cut (sp & fp & S & Fm & Site).
destruct(narrow_pair_history Qz1e.entry_call start (lower+1)(clock s+1) ltac:(lia) U P)as(U' & P').
destruct(paired_launch_words start s sp fp M Base U' P' Site)as(End & Al & Order).
unfold load_table;change(saved_words_check(theWord(gas_cell s rec 48))(theWord(gas_cell s rec 56))=true).
rewrite S,Fm;change(saved_words_check sp fp=true);unfold saved_words_check;rewrite !andb_true_iff,N.leb_le,frame_order_exact;auto.
Qed.

Theorem executing_resumed_parent {F}(start s t:state 64 F)lower root stack child rec parent prev tail:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
lower<=clock s ->nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail) ->
launch_chain start s root prev stack ->
active_child t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
(forall i,List.In i [16;48;56] ->gas_cell t prev i=gas_cell s prev i) ->executing_record t.
Proof.
intros M Base U P Cut Nest Launch E R Keep.
inversion Nest;subst.
match goal with H:nested_frames _ _ ((parent,prev)::tail) |- _ =>
destruct(nested_frame_geometry _ _ _ H)as((Fr & Gap & Rest) & _) end.
assert(Floor:scratchStart<=w2n prev).
{ match goal with H:frame_record child |- _=>destruct H as(Low & _)end;lia. }
exists parent,prev;split;[exact E|split;[exact R|split;[exact Fr|split;[exact Floor|split;[exact Gap|]]]]].
inversion Launch;subst.
- left;rewrite Keep by(cbn;auto);assumption.
- right;unfold load_table;change(saved_words_check(theWord(gas_cell t prev 48))(theWord(gas_cell t prev 56))=true).
rewrite !Keep by(cbn;auto).
apply(executing_launch_words start s lower prev M Base U P Cut);assumption.
Qed.
End Qz195a.

Module Qz195b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2c4 Qz2b6.

Import Qz2c5 Qz55 Qz2c2.
Import Qz2c6 Qz18.
Import Qze85.

Import Qze86 Qz3b5 Qzbfc Qz173 Qz186f Qz31b Qze3 Qz81 Qz54 Qz463 Qz461.
(* Publish the capture and the parent link in the same frame_start entry at which
   older frames are preserved. *)
Theorem publish_resume_capture {F} root (start s t:state 64 F) rec parent prev kind msg sp fp ret:
reached root start after_open s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent prev kind msg ->has_word s(strlit "child_mark")sp ->
has_word s(strlit "child_mem_mark")fp ->scalar_locals s(strlit "csnap"::resume_args) ->
launched_pair start s sp fp ->evaluate(after_open,s)=(Some(panSem.Return ret),t) ->
exists entry final out,reached root start(function_body guestFn_frame_start)entry /\mapped entry /\
clock t<=clock final /\clock final<=clock entry<=clock s /\globals entry=globals s /\frame_link entry rec parent prev kind msg /\launched_record start entry rec /\
(forall a,~resume_record_cells rec a ->memory entry a=memory s a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final.
Proof.
intros Path M Cur (Parent & Prev & Kind & Msg) Mark Mem Keys Launch Run.
assert(Path0:reached after_open s resume_setup s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]. }
pose proof Run as Bound;unfold after_open in Bound;do 2(rewrite(evaluate_eqn(Seq _ _))in Bound;cbn[evaluate_body]in Bound;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Bound;cbn[evaluate_body]in Bound).
destruct(binding_returns_with_clock after_open s s t _ _ _ _ _ ret Path0 Bound)
as(vs & b & ls & sh & v & mid & last & Args & Lookup & _ & Call & Here & Tail & End & _).
pose proof(returning_bind_shape _ _ _ _ s t ret vs b ls sh v mid Bound Args Lookup Call)as Shape.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn Lookup)as ->.
destruct v as[[w]|fs|ty fs];try discriminate Shape.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval]in Call;destruct(FLOOKUP _ _)in Call;try discriminate Call;
destruct(_ <=? 32)in Call;try discriminate Call;injection Call as _ <-.
set(u:=set_var (strlit "snapshot")(ValWord w)(set_locals(locals s)(empty_locals(set_locals ls(dec_clock s))))) in *.
assert(Ks:forall off key,List.In(off,key)resume_fields ->off<104 /\exists x,has_word u key x).
{ intros off key I;cbn[resume_fields List.In]in I.
repeat destruct I as[Eq|I];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with |-exists _,has_word _ ?k _=>destruct(Keys k ltac:(cbn[resume_args List.map List.In];intuition))as(x & X);exists x end;
unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_resume_record_frame after_open s resume_fields u last rec ret Here M Cur Ks Tail)
as(entry & final & out & Site & Me & Ge & Fields & Keep & Body & Last).
assert(Cells:forall i,i=0 \/i=8 \/i=16 \/i=40 ->gas_cell entry rec i=gas_cell s rec i).
{ intros i[->|[->|[->| ->]]];lazymatch goal with |-gas_cell _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Time:clock entry<=clock s).
{ exact(path_clock_bound _ _ _ _ Site). }
exists entry,final,out;split;[exact(reached_trans _ _ _ _ _ _ Path Site)|split;[exact Me|split;[exact(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Body)|split;[|split;[exact Ge|]]]]].
{ pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Body);pose proof(evaluate_clock _ _ _ _ Body);lia. }
assert(Zero:memory entry rec=memory s rec).
{ pose proof(Cells 0 ltac:(auto))as Z;unfold gas_cell in Z;now rewrite(proj1 WORD_ADD_0)in Z. }
split;[unfold frame_link;rewrite Zero,!Cells by tauto;auto|split].
- exists sp,fp;split;[apply(Fields 48 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mark|split;[apply(Fields 56 ltac:(lia));unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mem|]].
destruct Launch as(p & site & args & Visit & Called & Cut & Words).
exists p,site,args;split;[exact Visit|split;[exact Called|split;[lia|exact Words]]].
- exact(conj Keep(conj Body(eq_trans(f_equal (@memory_globals F) End) Last))).
Qed.
End Qz195b.

Module Qz195c.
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
Import Qz1959 Qz18a4 Qz171a Qze86 Qz195a Qz463 Qzf2.
Import Qzd78 Qze63.
Import Qz18ac Qz18a5 Qz18ad Qz3e3 Qz60f Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz477 Qz55 Qz321 Qze78 Qz3dc.
Local Example child_start_cap:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz195c.

Module Qz195d.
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
Import Qz1959 Qz18a4 Qz171a Qze86 Qz195a Qz463 Qzf2.
Import Qz195b Qz461 Qz2c5 Qz31b Qz186f.
Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d Qz4a Qz55 Qz63.
Import Qz195c Qz18ac Qz18ad Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31e Qz479 Qz165f Qz3dc.
Lemma prologue_writer_cell {F}(en z:state 64 F)a lower rr:
code en=guest_table ->evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->lower<=clock z ->
(forall site f args u body ls rt r t,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site u ->Qz81.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->lower<=clock t ->
memory t a=memory u a) ->memory z a=memory en a.
Proof.
intros Code Run Flow Cut Writers;set(P:=fun s:state 64 F=>memory s a=memory en a).
assert(Frame:forall u t,memory_globals t=memory_globals u ->P u ->P t).
{ intros u t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory u);auto. }
assert(Plan:preserves_phrase prologue en P prologue).
{ refine(invariant_check_sound prologue en P Frame (arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F)p Q u t r(path_code _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(path_code _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(prologue_reader_sound _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Run E)as T.
unfold P;rewrite(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia));exact Prev.
}
apply(Plan en rr z (reached_root _ _) eq_refl Run);destruct rr;[exact Flow|contradiction].
Qed.
End Qz195d.

Module Qz195e.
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
Import Qz1959 Qz18a4 Qz171a Qze86 Qz195a Qz463 Qzf2.
Import Qz195b Qz461 Qz2c5 Qz31b Qz186f.
Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d Qz4a Qz55 Qz63.
Import Qz195c Qz18ac Qz18ad Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31e Qz479 Qz165f Qz3dc.
Import Qz195d Qz18.

(* Any invariant stable under equal memory/globals survives the prologue, given every mutating call keeps it. *)
Lemma prologue_writer_inv {F}(en z:state 64 F)(P:state 64 F->Prop) lower rr:
code en=guest_table ->evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->lower<=clock z ->
(forall u t,memory_globals t=memory_globals u ->P u ->P t) ->P en ->
(forall site f args u body ls rt r t,prologue_mutates f=true ->calls_here site f args ->
reached prologue en site u ->Qz81.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->lower<=clock t ->P u ->
P t) ->P z.
Proof.
intros Code Run Flow Cut Frame Init Writers.
assert(Plan:preserves_phrase prologue en P prologue).
{ refine(invariant_check_sound prologue en P Frame (arithmetic_read_only prologue_reads)
(fun f=>prologue_reads f ||prologue_mutates f) _ _ prologue reflected_prologue).
- intros p Q u r t At Prev E _;apply(Frame u t);[|exact Prev].
exact(arithmetic_read_only_sound prologue_reads (@prologue_reader_sound F)p Q u t r(path_code _ _ Code _ _ At)E).
- intros site f args K Here u body ls rt r t At Prev Enter E Good.
apply orb_true_iff in K as[Reader|Writer].
+ destruct Enter as(vs & _ & L & _);pose proof(path_code _ _ Code _ _ At)as C;rewrite C in L.
apply(Frame u t);[exact(prologue_reader_sound _ Reader vs body ls rt L(set_locals ls(dec_clock u))t r C E)|exact Prev].
+ assert(Sub:reached prologue en body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];eauto using called_run,bound_run. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Run E)as T.
exact(Writers site f args u body ls rt r t Writer Here At Enter E Good ltac:(lia) Prev).
}
apply(Plan en rr z (reached_root _ _) Init Run);destruct rr;[exact Flow|contradiction].
Qed.

(* Lift a memaddrs-sensitive predicate to one stable under equal memory/globals, via mapped. *)
Definition mapped_lift {F}(Q:state 64 F->Prop)(x:state 64 F):=forall y,memory_globals y=memory_globals x ->mapped y ->Q y.
Lemma mapped_lift_frame {F}(Q:state 64 F->Prop) u t:memory_globals t=memory_globals u ->mapped_lift Q u ->mapped_lift Q t.
Proof. intros E L y Ey My;exact(L y(eq_trans Ey E)My). Qed.
Lemma mapped_lift_get {F}(Q:state 64 F->Prop) x:mapped x ->mapped_lift Q x ->Q x.
Proof. intros M L;exact(L x eq_refl M). Qed.
End Qz195e.

Module Qz195f.
Import Base.
Import list.
Import panLang.
Import panSem.
Import Qz616 Qz1210 Qz378 Qz1232 Qz479 Qz615 Qz4f5 Qz56 Qz55 Qzfcf SiteEm Qz477 Qz473 Qz81 Qze1 Qz5 Qz3 Qz1218 Qz31e.

Local Opaque evaluate.

Local Example dispatch_routes_portable:
forallb(fun p=>forallb portable_precompile(callees p))
(invariant_sites pure_statement precompile_dispatch)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem dispatch_keeps_assertion {F}(en t:state 64 F) r (frame:heap_assertion):
code en=guest_table ->
(forall site s f args body ls rt,
In site(invariant_sites pure_statement precompile_dispatch) ->
reached precompile_dispatch en site s ->calls_here site f args ->
portable_precompile f=true ->Qz81.entry_call s f args body ls rt ->
forall a,cells frame a ->invocation_cell_post a s body ls) ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
holds frame(memory en) ->holds frame(memory t).
Proof.
intros Code Calls Run Flow Own.
set(P:=fun s:state 64 F=>holds frame(memory s)).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s u Eq;pose proof(f_equal fst Eq)as Mem.
change(memory u=memory s)in Mem;unfold P;rewrite Mem;exact(fun OwnS=>OwnS). }
assert(Keep:preserves_phrase precompile_dispatch en P precompile_dispatch).
{ refine(checked_sites_sound precompile_dispatch en P Same pure_statement precompile_callee_quote
precompile_dispatch complete_precompile_funding_plan _ _).
- intros p _ Pure s o u At Prior Eval _.
exact(Same s u(arithmetic_read_only_sound _ (@no_reads_sound F) p Pure s u o
(path_code _ _ Code _ _ At)Eval)Prior).
- intros site f args Member _ Here s body ls rt o u At Prior Entry Eval Out.
assert(Portable:portable_precompile f=true).
{ pose proof(proj1(forallb_forall _ _)dispatch_routes_portable site Member)as Listed.
apply(proj1(forallb_forall _ _)Listed).
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[callees];left;reflexivity. }
apply(holds_local frame(memory s)(memory u));[|exact Prior].
intros a InFrame;exact(Calls site s f args body ls rt Member At Here Portable Entry a InFrame o u Eval Out). }
exact(Keep en r t (reached_root _ _) Own Run
ltac:(destruct r;[exact Flow|contradiction])).
Qed.
End Qz195f.

Module Qz1960.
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
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz17c Qz11f1 Qz120d Qz1212.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz122d Qz1216 Qz1220.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Fourth batch: pre_blake2f, closed with the interval-aware checker (ProvCheckI): signed i<8/16 loops give the indexed
   destinations h+i*8, m+i*8, out+i*8; blake2b_f has the explicit span h:64; blake2_g has the parameter interval
   contracts a,b,c,d in [0,15] (all call sites pass constants), so pa..pd = b2_v+a*8.. get the room 128-120=8.
   No new summarized calls and no new startup span: b2_v 128 is in statT. *)
Definition b2R:=strlit "pre_blake2f".
Definition b2S:=rootS3 b2R.
Definition b2T:=iter3 30 b2S [].
Definition b2sp(f:funname):list(nat*N):=if bool_decide(f=strlit "blake2b_f") then[(1%nat,64)] else tlook b2T f.
Definition b2isp(f:funname):list(nat*(N*N)):=if bool_decide(f=strlit "blake2_g") then[(0%nat,(0,15));(1%nat,(0,15));(2%nat,(0,15));(3%nat,(0,15))] else [].
Definition inB g:=memb g b2S.
Example b2_ok:chkI isW3 wreq3 b2sp inB statT b2isp [] [] [] [] (bodyof b2R)=true /\forallb(fcheckI isW3 wreq3 b2sp inB statT b2isp)b2S=true /\
root_keeps(bodyof b2R)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Strategy opaque [b2S b2T b2sp b2isp inB].
Section Closed4.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof b2R)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Lemma b4_fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB statT b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 b2_ok))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma b4_HG q(u:state 64 F):reached(bodyof b2R)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof b2R)start C(proj2(proj2 b2_ok))Start q u). Qed.
Lemma okH4:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok4:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed4_byte b0 e0 de dv(s:state 64 F) dst:act isW3(bodyof b2R)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actI_byte isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start [] [] C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 b4_fall b0 e0 de dv s dst). Qed.
Theorem closed4_wcall b0 e0 q(s:state 64 F) f args:act isW3(bodyof b2R)start b0 e0 q s ->calls_here q f args ->isW3 f=true ->
exists rs,wreq3 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(actI_wcall isW3 wreq3 b2sp inB statT b2isp H(bodyof b2R)start [] [] C Hd HS HAall(proj1 b2_ok)b4_HG okH4 sok4 b4_fall b0 e0 q s f args). Qed.


End Closed4.
End Qz1960.

Module Qz1961.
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
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz17c Qz11f1 Qz120d Qz1212.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz122d Qz1216 Qz1220 Qz1221.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Fifth batch: pre_alt_bn128_add, pre_alt_bn128_mul and pre_alt_bn128_pairing_check, closed with ProvCheckA.
   - Field-size contract alternatives: every function whose first parameter is fld is checked for fld in {1,2,12}
     (Fp, Fp2, Fq12; all entry points pass these literals), with its written point/element parameter spanning
     96*fld (out, else pt) or 32*fld (d, num, den).
   - Explicit spans where inference is too weak: fq12_reduce t:544, fq12_frob d:384.
   - Summarized calls beyond batch 3: bn254_init (requirement-free; its guarded summary is on lead) and fq12_inv
     (requirement d+384; its writers are covered by lead's EuclidUpdateFootprint/allocation/rotation modules).
   - Statics: statT ++ [bn_gamma 384; bn_expw 352] (installed by bn254_init in main's startup); okG over this table at
     reached states is the hypothesis HGB. *)
Definition isWB f:=isW3 f || bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Definition wreqB f args:=if bool_decide(f=strlit "bn254_init") then Some [] else
if bool_decide(f=strlit "fq12_inv") then match args with [d;_]=>Some[(d,384)] |_=>None end else wreq3 f args.
Definition statB:renv:=statT++[(strlit "bn_gamma",384);(strlit "bn_expw",352)].
Fixpoint reachB(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reachB n seen rest else if isWB f then reachB n seen rest else reachB n(f::seen)(callees(bodyof f)++rest) end end.
Definition rootSB r:=filter(fun f=>negb(isWB f))(reachB 5000 [] [r]).
Definition closed5:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul";"pre_alt_bn128_pairing_check"].
Definition nSB:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootSB r))closed5 [].
Definition nTB:=iter3 30 nSB [].
Definition hasfld f:=match Qz1024.params f with (k,_)::_=>bool_decide(k=strlit "fld") |_=>false end.
Fixpoint pidx(ps:list(varname*shape))(x:varname)(n:nat):option nat:=match ps with []=>None|(y,_)::r=>if bool_decide(y=x) then Some n else pidx r x(S n) end.
Definition pnames f:=map fst(Qz1024.params f).
Definition wrooms(f:funname):list(varname*N):=
if memb(strlit "out")(pnames f) then[(strlit "out",3)] else if memb(strlit "pt")(pnames f) then[(strlit "pt",3)]
else filter(fun p=>memb(fst p)(pnames f))[(strlit "d",1);(strlit "num",1);(strlit "den",1)].
Definition falt(f:funname)(c:N):list(nat*N)*list(nat*(N*N)):=
(flat_map(fun p=>match pidx(Qz1024.params f)(fst p)0 with Some j=>[(j,32*c*snd p)] |None=>[] end)(wrooms f),[(0%nat,(c,c))]).
Definition nspB(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook nTB f.
Definition nalts(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(nspB f,[])].
Example b5_ok:forallb(fun r=>chkA isWB wreqB nalts (fun g=>memb g nSB) statB [] [] [] [] (bodyof r))closed5=true /\
forallb(fcheckA isWB wreqB nalts (fun g=>memb g nSB) statB)nSB=true.
Proof. vm_compute;split;reflexivity. Qed.
Strategy opaque [nSB nTB nalts nspB rootSB].
Section Closed5.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed5.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup/runtime obligation (lead: statT ++ bn_workspace_spans at every reached state). *)
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof r)start q u ->okG H statB u.
Lemma b5_root:chkA isWB wreqB nalts (fun g=>memb g nSB) statB [] [] [] [] (bodyof r)=true.
Proof. pose proof(proj1 b5_ok)as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma b5_fall f:memb f nSB=true ->fcheckA isWB wreqB nalts (fun g=>memb g nSB) statB f=true.
Proof. intro M;pose proof(proj2 b5_ok)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma okH5:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok5:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed5_byte b0 e0 de dv(s:state 64 F) dst:act isWB(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(actA_byte isWB wreqB nalts (fun g=>memb g nSB) statB H(bodyof r)start [] [] C Hd HS HAall b5_root HGB okH5 sok5 b5_fall b0 e0 de dv s dst). Qed.
Theorem closed5_wcall b0 e0 q(s:state 64 F) f args:act isWB(bodyof r)start b0 e0 q s ->calls_here q f args ->isWB f=true ->
exists ie rs,iok ie s /\wreqB f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof. exact(actA_wcall isWB wreqB nalts (fun g=>memb g nSB) statB H(bodyof r)start [] [] C Hd HS HAall b5_root HGB okH5 sok5 b5_fall b0 e0 q s f args). Qed.


End Closed5.
End Qz1961.

Module Qz1962.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz122d Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d ShaEffect RmdEffect Qzaf9 Qzafc Qz1244 Qze89 Qz123e Qz1239 Qz1233 Qz123f Qz1241 Qz1232 Qzde Qze7a Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz4f Qz159 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition omitted3 := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:
forallb(fun f=>standard_precompile_helper f || memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz1212.bodyof r)(rootS3 r) f (fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz1212.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1962.

Module Qz1963.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1212 Qz122d Qz1960 Qz1211 Qz1024 Qz1220 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18.

Open Scope N_scope.
Local Opaque evaluate.

Local Example batch1_call_check:
forallb(fun r=>checked_activation_calls isW1
(Qz1212.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check:
checked_activation_calls isW3
(Qz1212.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz81.entry_call caller b2R args(Qz1212.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz1212.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz1212.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz1212.bodyof b2R)en
[] [] (proj1 Map)scratch_word(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz1212.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz1963.

Module Qz1964.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1212 Qz122c Qz1211 Qz1024 Qz1249 Qz1214 Qz1210 Qz1241 Qz123d Qz44f Qz44e Qz41a Qz418 Qz416 Qz414 Qz7 Qz17c Qz81 Qze1 Qz31e Qz1e Qz5 Qz3 Qz18 Qz378.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition recovery_keccak_length(args:list(exp 64)):bool:=
match nth_error args 1 with
|Some(Const size)=>bool_decide(size=n2w 64)
|_=>false
end.

Local Example signature_keccak_arguments:
forallb(fun r=>checked_activation_arguments isW1 (Qz1212.bodyof r)(rootS r)
(strlit "keccak256")recovery_keccak_length)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example signature_keccak_keys:
forallb(fun r=>keeps_key(strlit "keccak_st")after_keccak_init(Qz1212.bodyof r) &&
keeps_key(strlit "keccak_pad")after_keccak_init(Qz1212.bodyof r))closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Example observed_keccak_decl:
FLOOKUP guest_table(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Theorem initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
forall b entry p s actual bd actual_ls actual_rt ret t,
act isW1(Qz1212.bodyof r)en b entry p s ->
calls_here p(strlit "keccak256")actual ->
Qz81.entry_call s(strlit "keccak256")actual bd actual_ls actual_rt ->
evaluate(bd,set_locals actual_ls(dec_clock s))=(Some(panSem.Return ret),t) ->
forall frame, (forall a,cells frame a ->scratchStart<=w2n a) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros Decls Visit Batch Here Enter en b entry p s actual bd als art ret t
At Call EnterHash Return frame Above Own.
pose proof(batch2_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Enter)
as(Map & Rooms & _ & _ & Alloc).
assert(Code:code en=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
pose proof(act_reached isW1 _ _ _ _ _ _ At)as Path.
pose proof(path_code _ _ Code _ _ Path)as SiteCode.
destruct(closed2_wcall r scratchStart en Batch Code Hd (N.le_refl _) Alloc Rooms
b entry p s(strlit "keccak256") actual At Call eq_refl)as(rs & Need & Room).
pose proof(proj1(forallb_forall _ _)signature_keccak_arguments r Batch)as Checked.
pose proof(activation_arguments_sound isW1(Qz1212.bodyof r)en(rootS r)
(strlit "keccak256")recovery_keccak_length b entry p s actual Code Checked At Call)as ExactLength.
destruct actual as[|source[|length[|dest[|extra more]]]];try discriminate Need.
change(Some[(dest,32)]=Some rs)in Need;injection Need as <-.
change((match length with Const w=>bool_decide(w=n2w 64)|_=>false end)=true)in ExactLength.
destruct length;try discriminate ExactLength.
apply bool_decide_spec in ExactLength;subst.
destruct(checked_scalar_call_argument s(strlit "keccak256")[source;Const(n2w 64);dest]
bd als art _ _ _ 2%nat(strlit "out")dest SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(out & -> & EvalOut & Out).
destruct(checked_scalar_call_argument s(strlit "keccak256")[source;Const(n2w 64);dest]
_ als art _ _ _ 1%nat(strlit "n")(Const(n2w 64))SiteCode EnterHash observed_keccak_decl eq_refl eq_refl)
as(n & _ & EvalLen & Len).
change(Some(ValWord(n2w 64:word 64))=Some(ValWord n))in EvalLen;injection EvalLen as <-.
pose proof(Room dest 32 out(or_introl eq_refl)EvalOut)as OutRoom.
destruct(initialized_precompile_heap_and_sponge input ctxt initial k site caller Decls Visit Mark)
as(_ & StatePtr & PadPtr & AlignState & AlignPad & StateRoom & PadRoom).
pose proof(proj1(forallb_forall _ _)signature_keccak_keys r Batch)as Keeps.
apply andb_true_iff in Keeps as(KeepState & KeepPad).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(ClosedState & ClosedPad).
pose proof(proj2(reached_keeps_key _ _ ClosedState _ en _ _ Code KeepState Path))as StateAt.
pose proof(proj2(reached_keeps_key _ _ ClosedPad _ en _ _ Code KeepPad Path))as PadAt.
change(FLOOKUP(globals s)(strlit "keccak_st")=FLOOKUP(globals caller)(strlit "keccak_st"))in StateAt.
change(FLOOKUP(globals s)(strlit "keccak_pad")=FLOOKUP(globals caller)(strlit "keccak_pad"))in PadAt.
rewrite StatePtr in StateAt;rewrite PadPtr in PadAt.
assert(Front:w2n sponge_frontier<=scratchStart)by(vm_compute;discriminate).
assert(Fits:hash_permissions frame sponge_state_address sponge_pad_address out).
{ repeat split;intros a Cell [Hit _];specialize(Above a Cell);lia. }
exact(keccak256_preserves_frame (set_locals als(dec_clock s)) t
sponge_state_address sponge_pad_address out 64 ret SiteCode StateAt PadAt Out Len
ltac:(vm_compute;reflexivity) AlignState AlignPad ltac:(lia) ltac:(lia) ltac:(lia)
Return frame Fits Own).
Qed.
End Qz1964.

Module Qz1965.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz122c Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1964 Qz1238 Qz1218 Qz318 Qze3 Qze89 Qz123e Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz378 Qze7a Qz17a Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:
forallb(excluded_entry byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:
forallb(fun r=>checked_activation_calls isW1 (Qz1212.bodyof r)(rootS r)
signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en (rootS r)
signature_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz1212.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(excluded_body _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz1965.

Module Qz1966.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzf6 Qz51 Qz8c Qz1c6 Qz41a Qz4f Qz3ab Qz120d Qz1024 Qz17c ProtectedGlobal Qz31a Qz5 Qz3 Qz81 Qz456.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bn_workspace_globals (g:fmap mlstring(panSem.v 64)):Prop:=
exists gamma exponents,
FLOOKUP g(strlit "bn_gamma")=Some(ValWord gamma) /\
FLOOKUP g(strlit "bn_expw")=Some(ValWord exponents) /\
gamma<>n2w 0 /\w2n gamma+384<=scratchStart /\w2n exponents+352<=scratchStart.

Definition bn_workspace_rooms {F}(s:state 64 F):Prop:=bn_workspace_globals(globals s).
Definition bn_keys:=[strlit "bn_gamma";strlit "bn_expw"].

Definition bn_workspace_spans:renv:=[(strlit "bn_gamma",384);(strlit "bn_expw",352)].

Local Abbreviation bn_initializer:=(function_body guestFn_bn254_init).
Local Definition bn_loaded_guard:exp 64:=
Cmp NotEqual (Var Global(strlit "bn_gamma")) (Const(n2w 0)).
Local Definition bn_loaded_check:prog 64:=If bn_loaded_guard (panLang.Return(Const(n2w 0))) panLang.Skip.

Local Definition alloc_product key left right:prog 64:=
Call(Some(Some(Global,key),None))(strlit "alloc")[Panop Mul[Const(n2w left);Const(n2w right)]].
Local Definition make_gamma:=alloc_product(strlit "bn_gamma")6 64.
Local Definition make_exponents:=alloc_product(strlit "bn_expw")44 8.
Local Definition after_gamma_alloc:prog 64:=
match bn_initializer with Seq _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Local Definition exponent_scope:=after_stores 12 after_gamma_alloc.
Local Definition after_exponent_alloc:prog 64:=
match exponent_scope with Seq _ tail=>tail|_=>panLang.Skip end.
Local Example bn_initializer_shape:
bn_initializer=Seq bn_loaded_check(Seq make_gamma after_gamma_alloc) /\
exponent_scope=Seq make_exponents after_exponent_alloc.
Proof. split;reflexivity. Qed.

Local Lemma gamma_test_value {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->
eval s bn_loaded_guard=Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1)).
Proof.
intro Pointer;unfold bn_loaded_guard;cbn[eval];rewrite Pointer.
change(Some(ValWord((if negb(bool_decide(gamma=n2w 0))then n2w 1 else n2w 0):word 64))=
Some(ValWord(if bool_decide(gamma=n2w 0)then n2w 0 else n2w 1))).
destruct(bool_decide(gamma=n2w 0));reflexivity.
Qed.

Local Lemma loaded_check_returns {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_loaded_check,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(evaluate_eqn bn_loaded_check);cbn[bn_loaded_check evaluate_body].
rewrite(gamma_test_value s gamma Pointer).
destruct(bool_decide(gamma=n2w 0))eqn:Test;
[apply bool_decide_spec in Test;contradiction|].
cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true.
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body eval];reflexivity.
Qed.

Theorem initialized_bn254_guard_returns {F}(s:state 64 F) gamma:
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord gamma) ->gamma<>n2w 0 ->
evaluate(bn_initializer,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros Pointer Nonzero.
rewrite(proj1 bn_initializer_shape),evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(loaded_check_returns s gamma Pointer Nonzero);reflexivity.
Qed.

Local Lemma same_global_allocation {F}(s:state 64 F) key e n:
eval s e=Some(ValWord(n2w n)) ->
evaluate(Call(Some(Some(Global,key),None))(strlit "alloc")[e],s)=
evaluate(allocate_global_bytes key n,s).
Proof.
intro Exact;unfold allocate_global_bytes.
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[e])).
rewrite(evaluate_eqn(Call(Some(Some(Global,key),None))(strlit "alloc")[Const(n2w n)])).
cbn[evaluate_body OPT_MMAP];rewrite Exact;reflexivity.
Qed.

Local Lemma prefix_stores_keep_globals {F} n p(s t:state 64 F) ret:
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists en,globals en=globals s /\code en=code s /\
evaluate(after_stores n p,en)=(Some(panSem.Return ret),t).
Proof.
revert p s;induction n as[|n IH];intros p s Run;[exists s;auto|].
destruct p;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct p1;try(exists s;split;[reflexivity|split;[reflexivity|exact Run]]).
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Write & Tail).
destruct(IH _ _ Tail)as(en & Globals & Code & Rest).
exists en;split;[rewrite Globals;exact(proj2(store_keeps_bindings _ _ _ _ Write))|].
split;[rewrite Code;exact(evaluate_code_invariant _ _ _ _ Write)|exact Rest].
Qed.

Theorem bn254_init_installs_workspaces {F}(s t:state 64 F)hp ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
sourceBase<=w2n hp<=w2n heap_limit ->
evaluate(bn_initializer,s)=(Some(panSem.Return ret),t) ->
bn_workspace_rooms t.
Proof.
intros Code Zero Heap (Low & High) Run.
rewrite(proj1 bn_initializer_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn bn_loaded_check)in Run;cbn[bn_loaded_check evaluate_body]in Run.
rewrite(gamma_test_value s (n2w 0) Zero)in Run.
cbn[ValWord]in Run.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run.
rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
destruct(returning_sequence make_gamma after_gamma_alloc s t ret eq_refl Run)as(u & GAllocate & Gamma).
unfold make_gamma,alloc_product in GAllocate;
rewrite(same_global_allocation s (strlit "bn_gamma") (Panop Mul[Const(n2w 6);Const(n2w 64)]) 384 eq_refl)in GAllocate.
destruct(allocate_global_layout s u(strlit "bn_gamma")384 hp Code Heap High
ltac:(vm_compute;reflexivity)GAllocate)as(Grow & NextLimit & _ & GGlobals).
set(next:=heap_next hp(n2w 384))in *.
destruct(prefix_stores_keep_globals 12 after_gamma_alloc u t ret Gamma)as(v & Before & CodeBefore & Exp).
change(evaluate(exponent_scope,v)=(Some(panSem.Return ret),t))in Exp.
rewrite(proj2 bn_initializer_shape)in Exp.
destruct(returning_sequence make_exponents after_exponent_alloc v t ret eq_refl Exp)as(w & EAllocate & End).
unfold make_exponents,alloc_product in EAllocate;
rewrite(same_global_allocation v (strlit "bn_expw") (Panop Mul[Const(n2w 44);Const(n2w 8)]) 352 eq_refl)in EAllocate.
assert(Cv:code v=guest_table).
{ rewrite CodeBefore,(evaluate_code_invariant _ _ _ _ GAllocate);exact Code. }
assert(NextHeap:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)).
{ rewrite Before,GGlobals,!FLOOKUP_UPDATE;reflexivity. }
destruct(allocate_global_layout v w(strlit "bn_expw")352 next Cv NextHeap NextLimit
ltac:(vm_compute;reflexivity)EAllocate)as(ExpRoom & ExpLimit & _ & ExpGlobals).
assert(Cw:code w=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ EAllocate);exact Cv).
assert(GammaAfter:FLOOKUP(globals t)(strlit "bn_gamma")=FLOOKUP(globals w)(strlit "bn_gamma")).
{ exact(run_keeps_key _ _ (no_callees_checked _) (after_exponent_alloc,w) Cw
ltac:(vm_compute;reflexivity) _ _ End). }
assert(ExpAfter:FLOOKUP(globals t)(strlit "bn_expw")=FLOOKUP(globals w)(strlit "bn_expw")).
{ exact(run_keeps_key _ _ (no_callees_checked _) (after_exponent_alloc,w) Cw
ltac:(vm_compute;reflexivity) _ _ End). }
exists hp,next;split.
- rewrite GammaAfter,ExpGlobals,Before,GGlobals,!FLOOKUP_UPDATE;reflexivity.
- split;[rewrite ExpAfter,ExpGlobals,!FLOOKUP_UPDATE;reflexivity|].
change(w2n heap_limit)with scratchStart in *.
split.
+ intro Empty;rewrite Empty in Low.
exact(Low eq_refl).
+ exact(conj(N.le_trans _ _ _ Grow NextLimit)(N.le_trans _ _ _ ExpRoom ExpLimit)).
Qed.

Lemma bn_guarded_child {F}(s:state 64 F)p t:
bn_workspace_rooms s ->child_run bn_initializer s p t ->
local_global_check bn_keys p /\bn_workspace_rooms t.
Proof.
intros Live Step;pose proof Live as(gamma & exponents & G & E & NZ & B & C).
rewrite(proj1 bn_initializer_shape)in Step;inversion Step;subst.
- split;[|exact Live].
intros key Member;reflexivity.
- match goal with Run:evaluate(bn_loaded_check,s)=(None,_)|-_=>
rewrite(loaded_check_returns s gamma G NZ)in Run;discriminate Run end.
Qed.
End Qz1966.

Module Qz1967.
Import Base.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qz17c Qz456 Qz17b Qz319 Qz81 Qz31e Qze1 Qz5 Qz1010.

Open Scope N_scope.

Section GuardedGlobals.
Context {F : Type} (keys : list mlstring) (valid : fmap mlstring (panSem.v 64) -> Prop).
Hypothesis agrees : forall g h,
(forall k, List.In k keys -> FLOOKUP h k = FLOOKUP g k) -> valid g -> valid h.

Variable guarded : prog 64 -> Prop.
Hypothesis guarded_return : forall p (s : state 64 F),
guarded p -> global_post valid 0 p s.
Hypothesis guarded_child : forall p (s : state 64 F) q u,
guarded p -> valid (globals s) -> child_run p s q u ->
local_global_check keys q /\ valid (globals u).
Hypothesis checked_entry : forall (s : state 64 F) f args body ls rt,
code s=guest_table -> Qz81.entry_call s f args body ls rt ->
guarded body \/ local_global_check keys body.

Local Definition screened p := guarded p \/ local_global_check keys p.
Local Opaque evaluate guest_table.

Local Lemma checked_local_child p (s : state 64 F) q u :
local_global_check keys p -> lchild p s q u -> local_global_check keys q.
Proof.
intros Checked Step key Member.
specialize(Checked key Member).
destruct Step;try exact Checked;cbn[keeps_key]in Checked.
all:try(apply Bool.andb_true_iff in Checked as[A B];try assumption).
- destruct(negb _);assumption.
- apply Bool.andb_true_iff in B;tauto.
Qed.

Local Lemma checked_child p (s : state 64 F) q u :
code s=guest_table -> local_global_check keys p -> child_run p s q u -> screened q.
Proof.
intros Code Check Step.
destruct(child_cases p s q u Step)as[Local|(f & args & ls & rt & _ & Entry & ->)].
- right;exact(checked_local_child p s q u Check Local).
- exact(checked_entry s f args q ls rt Code Entry).
Qed.

Local Lemma screened_post (x : prog 64 * state 64 F) :
code (snd x)=guest_table -> screened (fst x) -> global_post valid 0 (fst x) (snd x).
Proof.
induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros Code [Guard|Check];[exact(guarded_return p s Guard)|].
refine(global_step_post keys valid agrees 0 p s Code Check _).
intros q u Step.
assert(Cu:code u=guest_table).
{ exact(path_code p s Code q u(reached_child _ _ _ _ _ _ (reached_root p s) Step)). }
exact(IH(q,u)(child_decreases _ _ _ _ Step)Cu(checked_child p s q u Code Check Step)).
Qed.

Theorem guarded_globals_at_sites root (start : state 64 F) :
code start=guest_table -> local_global_check keys root -> valid (globals start) ->
forall p s, reached root start p s -> valid (globals s).
Proof.
intros Code Check First p s Route.
assert(Each : screened p /\ valid(globals s)).
{ induction Route as[|a en b out Route [Safe Live] Step].
- exact(conj(or_intror Check)First).
- destruct Safe as[Guard|Safe].
+ destruct(guarded_child a en b out Guard Live Step)as[CheckB LiveB].
exact(conj(or_intror CheckB)LiveB).
+ assert(Ce:code en=guest_table)by exact(path_code _ _ Code _ _ Route).
split;[exact(checked_child a en b out Ce Safe Step)|].
assert(Post:forall q u,child_run a en q u ->global_post valid 0 q u).
{ intros q u Edge.
pose proof(path_code _ _ Code _ _ (reached_child _ _ _ _ _ _ Route Edge))as Cu.
exact(screened_post(q,u)Cu(checked_child a en q u Ce Safe Edge)). }
destruct Step;try exact Live.
* exact(Post _ _ (seq_left_run _ _ _) _ _ H Logic.I (N.le_0_l _) Live).
* exact(Post _ _ (while_body_run _ _ _ _ H H0 H1) _ _ H2
ltac:(destruct H3 as[->| ->];exact Logic.I) (N.le_0_l _) Live).
* exact(Post _ _ (called_run _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) Live).
* exact(Post _ _ (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 Logic.I (N.le_0_l _) Live). }
exact(proj2 Each).
Qed.
End GuardedGlobals.
End Qz1967.

Module Qz1968.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1966 Qz1967 Qz456 Qz17c Qze79 Qz5 Qz3 Qz81 Qze1 Qz5bd Qz1210 Qz625 Qz44c Qz44d Qz76 Qz63 Qz4f Qz18 Qz44a Qz453 Qz4 Qz8f Qz173 Qz450 Qz1e Qz23 Qze3 Qz1024 Qz120d.

Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation init_body := (function_body guestFn_bn254_init).
Local Definition bn_init_name := strlit "bn254_init".

Local Definition checks_bn p :=
keeps_key (strlit "bn_gamma") (fun _=>true) p &&
keeps_key (strlit "bn_expw") (fun _=>true) p.
Local Definition checks_bn_entry (e:funname*(list(varname*shape)*(prog 64*shape))) :=
bool_decide(fst e=bn_init_name) || checks_bn(fst(snd(snd e))).
Local Example bn_entries_checked:
forallb checks_bn_entry (functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example bn_init_decl:
FLOOKUP guest_table bn_init_name=Some([],(init_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma checks_bn_sound p:checks_bn p=true ->local_global_check bn_keys p.
Proof.
unfold checks_bn,bn_keys;rewrite andb_true_iff;intros[A B] k [<-|[<-|[]]];assumption.
Qed.

Local Lemma bn_entry {F}(s:state 64 F) f args body ls rt:
code s=guest_table -> Qz81.entry_call s f args body ls rt ->
body=init_body \/local_global_check bn_keys body.
Proof.
intros Code (vs & Args & Lookup & Tick).
destruct(bool_decide(f=bn_init_name))eqn:IsInit.
- left;apply bool_decide_spec in IsInit;subst f.
exact(mapped_body _ _ _ _ _ _ _ _ _ Code bn_init_decl Lookup).
- right;unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[params[pc result_shape]]|]eqn:Decl;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)bn_entries_checked _
(Qze79.guest_table_in _ _ Decl))as Check.
unfold checks_bn_entry in Check;cbn[fst snd]in Check;rewrite IsInit in Check.
exact(checks_bn_sound _ Check).
Qed.

Local Lemma bn_agrees g h:
(forall k,In k bn_keys ->FLOOKUP h k=FLOOKUP g k) ->
bn_workspace_globals g ->bn_workspace_globals h.
Proof.
intros Same(gamma & exponents & G & E & NZ & B & C).
exists gamma,exponents;rewrite (Same(strlit "bn_gamma")),(Same(strlit "bn_expw")) by (cbn[bn_keys In];auto).
exact(conj G(conj E(conj NZ(conj B C)))).
Qed.

Lemma bn_warm_return {F}(s:state 64 F):
bn_workspace_rooms s ->
evaluate(init_body,s)=(Some(panSem.Return(ValWord(n2w 0))),empty_locals s).
Proof.
intros(gamma & exponents & G & E & NZ & B & C).
exact(initialized_bn254_guard_returns s gamma G NZ).
Qed.

Theorem bn_workspaces_at_sites {F} p (s:state 64 F):
code s=guest_table ->checks_bn p=true ->bn_workspace_rooms s ->
forall q t,reached p s q t ->bn_workspace_rooms t.
Proof.
intros Code Check First.
refine(guarded_globals_at_sites bn_keys bn_workspace_globals bn_agrees
(fun body=>body=init_body) _ _ bn_entry p s Code(checks_bn_sound _ Check)First).
- intros body en -> r out Run _ _ Live.
rewrite(bn_warm_return en Live)in Run;injection Run as <- <-;exact Live.
- intros body en q out -> Live Step;exact(bn_guarded_child en q out Live Step).
Qed.

Local Definition before_bn_init := fst(split_sequence 7 main_body).
Local Definition after_mem_before_bn := fst(split_sequence 6 after_mem_init).
Local Definition bn_call :prog 64:=panLang.Call(Some(None,None))bn_init_name [].
Local Definition bn_runtime := snd(split_sequence 8 main_body).

Local Definition bn_cold_callees f:=fork_startup f && negb(bool_decide(f=bn_init_name)).
Local Example bn_cold_closed:
forallb(Qz17c.entry_ok(strlit "bn_gamma")bn_cold_callees)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example bn_startup_checked:
init_spine portable_precompile_call fork_startup 8 main_body=true /\
arena_check checkpoint_env after_mem_before_bn=true /\
keeps_key (strlit "bn_gamma") bn_cold_callees before_bn_init=true /\
checks_bn bn_runtime=true /\
declared_literal(strlit "bn_gamma")(n2w 0)false guestAst=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Local Opaque before_bn_init after_mem_before_bn bn_runtime.

Local Lemma none_sequence {F} a b (s t:state 64 F):
evaluate(Seq a b,s)=(None,t) ->
exists en,evaluate(a,s)=(None,en) /\evaluate(b,en)=(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(a,s))as[[flow|]en]eqn:A;[discriminate|].
intro B;exists en;exact(conj eq_refl B).
Qed.

Local Transparent before_bn_init after_mem_before_bn.
Local Lemma returning_startup_bn {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "bn_gamma")=Some(ValWord(n2w 0)) ->
evaluate(fst(split_sequence 8 main_body),s)=(None,t) ->
bn_workspace_rooms t.
Proof.
intros Map Base Zero Boot.
pose proof(split_sequence_evaluate 7(fst(split_sequence 8 main_body))s)as Split.
change(evaluate(fst(split_sequence 8 main_body),s)=
evaluate(Seq before_bn_init(Seq bn_call panLang.Skip),s))in Split.
rewrite Split in Boot.
destruct(none_sequence _ _ _ _ Boot)as(en & Prefix & Rest).
destruct(none_sequence _ _ _ _ Rest)as(done & Init & End).
rewrite(evaluate_eqn panLang.Skip)in End;injection End as <-.
pose proof(mapped_preserved _ _ _ _ Prefix Map)as At.
destruct bn_startup_checked as(_ & ArenaCheck & KeepGamma & _ & _).
assert(Gamma:FLOOKUP(globals en)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ rewrite(run_keeps_key _ _ bn_cold_closed (before_bn_init,s) (proj1 Map) KeepGamma _ _ Prefix).
exact Zero. }
assert(Arenas:guest_arenas en).
{ change(evaluate(Seq first_initializer after_mem_before_bn,s)=(None,en))in Prefix.
destruct(none_sequence _ _ _ _ Prefix)as(mid & Mem & Tail).
exact(arena_check_sound checkpoint_env checkpoint_env_sound _ ArenaCheck
mid en None (mapped_preserved _ _ _ _ Mem Map)(first_initializer_arenas s mid Map Base Mem)Tail Logic.I). }
destruct Arenas as(hp & fp & sp & (Heap & _ & _) & (Low & High & _)).
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I)
as(vs & body & ls & sh & value & out & Args & Lookup & Return & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 At) bn_init_decl Lookup)as ->.
exact(bn254_init_installs_workspaces (set_locals ls(dec_clock en)) out hp value
(proj1 At) Gamma Heap (conj Low High) Return).
Qed.

Local Transparent guest_table bn_runtime.
Theorem initialized_bn_workspaces input ctxt initial k site caller:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
portable_precompile_call site=true ->
forall p t,reached site caller p t ->bn_workspace_rooms t.
Proof.
intros Decls Visit Mark p t Tail.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
assert(Base:base_addr start=n2w sourceBase)by exact(Qz450.declaration_base _ _ _ Decls).
destruct bn_startup_checked as(Spine & _ & _ & Safe & CheckZero).
assert(Zero:FLOOKUP(globals start)(strlit "bn_gamma")=Some(ValWord(n2w 0))).
{ exact(declared_literal_sound (strlit "bn_gamma")(n2w 0)guestAst _ initial false
(fun Bad=>False_rect _(Bool.diff_false_true Bad))Decls CheckZero). }
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & used & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs & Args & Lookup & Tick);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]
end.
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine portable_precompile_call fork_startup 8 main_body main site caller
(proj1 portable_precompiles_after_startup)(proj1 Map)Spine Mark Within)
as(ready & Boot & At).
change(reached bn_runtime ready site caller)in At.
pose proof(returning_startup_bn main ready Map Base Zero Boot)as Rooms.
pose proof(mapped_preserved _ _ _ _ Boot (Map:mapped main))as Ready.
exact(bn_workspaces_at_sites bn_runtime ready (proj1 Ready)Safe Rooms p t
(reached_trans _ _ _ _ _ _ At Tail)).
Qed.

Lemma bn_workspace_okG {F}(s:state 64 F):
bn_workspace_rooms s ->okG scratchStart bn_workspace_spans s.
Proof.
intros(gamma & exponents & G & E & NZ & B & C) key size ptr Member Bind.
cbn[bn_workspace_spans In]in Member;destruct Member as[Eq|[Eq|[]]];
injection Eq as <- <-.
- rewrite G in Bind;injection Bind as <-;exact B.
- rewrite E in Bind;injection Bind as <-;exact C.
Qed.
End Qz1968.

Module Qz1969.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1966 Qz1968 Qz1961 Qz1249 Qz1210 Qz120d Qz1024 Qz1212 Qz1e Qz81 Qze1 Qz31e Qz5 Qz3 Qze3 Qz18 Qz4f Qz159 Qz1218.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.

Local Example batch5_keeps_statics:
forallb(fun r=>root_keeps(Qz1212.bodyof r))closed5=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch5_layout input ctxt initial k site caller r args ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
let en:=set_locals ls(dec_clock caller)in
mapped en /\
(forall y sh args0 tail s,reached(Qz1212.bodyof r)en(DecCall y sh(strlit "alloc")args0 tail)s ->
exists hp,heap_ptr_at s hp /\w2n hp<=scratchStart) /\
(forall p s,reached(Qz1212.bodyof r)en p s ->
bn_workspace_rooms s /\okG scratchStart statB s).
Proof.
intros Decls Visit Batch Here Entry en.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
refine(conj Map(conj Heap _)).
intros p s Route.
assert(FromCaller:reached site caller p s).
{ eapply reached_trans;[|exact Route].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
pose proof(initialized_bn_workspaces input ctxt initial k site caller Decls Visit Mark p s FromCaller)
as Bn.
split;[exact Bn|].
pose proof(okG_reached scratchStart (Qz1212.bodyof r)en (proj1 Map)
(proj1(forallb_forall _ _)batch5_keeps_statics r Batch)Room p s Route)as Static.
pose proof(bn_workspace_okG s Bn)as Pairing.
change(okG scratchStart(statT++bn_workspace_spans)s).
intros key span base Member Value;apply in_app_or in Member as[InStatic|InPairing].
- exact(Static key span base InStatic Value).
- exact(Pairing key span base InPairing Value).
Qed.

Theorem initialized_bn_warm_call input ctxt initial k site caller p s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
portable_precompile_call site=true ->
reached site caller p s ->calls_here p(strlit "bn254_init")args ->
code s=guest_table ->Qz81.entry_call s(strlit "bn254_init")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory t=memory s.
Proof.
intros Decls Visit Mark At Here Code Entry Run.
pose proof(reached_child _ _ _ _ _ _ At(call_child p s _ args body ls rt Here Entry))as Entered.
pose proof(initialized_bn_workspaces input ctxt initial k site caller
Decls Visit Mark body(set_locals ls(dec_clock s))Entered)as Warm.
pose proof(Qz1218.entry_body s _ args body ls rt Code Entry)as ->.
change(evaluate(function_body guestFn_bn254_init,set_locals ls(dec_clock s))=(r,t))in Run.
rewrite(bn_warm_return _ Warm)in Run;injection Run as <- <-;reflexivity.
Qed.
End Qz1969.

Module Qz196a.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1961 Qz1212 Qz122d Qz1211 Qz1024 Qz1221 Qz1969 Qz1210 Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz18 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition pairing_helper f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:
forallb(fun r=>checked_activation_calls isWB
(Qz1212.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz81.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz81.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz81.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz1212.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz1212.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz1212.bodyof r)en [] [] (proj1 Map)scratch_word(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz1212.bodyof r)en nSB
pairing_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_observed_cell s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz196a.

Module Qz196b.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2f6 Qz2f5 Qz63 Qz18 Qz1 Qz5 Qz3 Qz21b Qz12b Qzd4 Qz2ec.

Open Scope N_scope.
Local Opaque evaluate.

Definition polynomial_room {F}(s:state 64 F) key:Prop:=
exists base,has_word s key base /\polynomial_region base.




Theorem polynomial_submul_keeps_high_cell {F}(s t:state 64 F) dst shift degree ret a:
code s=guest_table ->
has_word s(strlit "a")dst ->has_word s(strlit "s")(n2w shift) ->
has_word s(strlit "db")(n2w degree) ->shift+degree<13 ->
w2n dst+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code A S D Fits Room Above Run.
refine(bounded_submul_preserves s t dst shift degree ret a Code A S D Fits _ Run).
intros i Index;unfold outside_slot;intros j Lane Eq.
apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.

Import Qz21f Qz21a Qz1c Qz42 Qz51 Qz156 Qz4f5 Qz56 Qz55 Qz9d Qz40.

Local Ltac array_name := cbn[array_names map In];auto 8.

Theorem rotation_keeps_polynomial_rooms {F}(s t:state 64 F):
code s=guest_table ->
(forall key,In key array_names ->polynomial_room s key) ->
evaluate(rotate_after_division,s)=(None,t) ->
forall key,In key array_names ->polynomial_room t key.
Proof.
intros Code Rooms Run.
destruct(Rooms(strlit "r0")ltac:(array_name))as(a & R0 & A).
destruct(Rooms(strlit "r1")ltac:(array_name))as(b & R1 & B).
destruct(Rooms(strlit "s0")ltac:(array_name))as(x & S0 & X).
destruct(Rooms(strlit "s1")ltac:(array_name))as(y & S1 & Y).
destruct(Rooms(strlit "tmp")ltac:(array_name))as(tmp & Tmp & T).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
assert(Narrow:w2n tmp+416<dimword 64).
{ destruct T as(_ & Bound & _);unfold scratchStart in Bound.
change(dimword 64)with 18446744073709551616;lia. }
destruct(euclid_rotation_result s t a b x y tmp Code R0 R1 S0 S1 Tmp Narrow Run)
as(R0' & R1' & S0' & S1' & Tmp' & _).
assert(Q':has_word t(strlit "q")q).
{ unfold has_word;rewrite(framed_sound (strlit "q")rotate_after_division eq_refl _ _ _ Run Logic.I).
exact Q. }
cbn[array_names map In];intros key InArray.
destruct InArray as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exists b;exact(conj R0' B).
- exists a;exact(conj R1' A).
- exists y;exact(conj S0' Y).
- exists tmp;exact(conj S1' T).
- exists q;exact(conj Q' Qroom).
- exists x;exact(conj Tmp' X).
Qed.

Theorem rotation_keeps_high_cell {F}(s t:state 64 F) tmp a:
code s=guest_table ->has_word s(strlit "tmp")tmp ->
w2n tmp+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(rotate_after_division,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Code Tmp Room Above Run.
destruct(seq_done _ _ _ _ Run)as(v & Copy & Decl).
destruct(normal_decl _ _ _ _ _ _ Decl)as(j & z & [= <-] & Tail & ->).
set(entry:=set_var(strlit "j")(ValWord(n2w 0))v)in Tail.
destruct(seq_done _ _ _ _ Tail)as(u & Loop & Swap).
destruct(Qz156.copy_call_range s v
(Var Local(strlit "tmp"))(Var Local(strlit "s0"))(Const(n2w 416))tmp 416
Code Tmp eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia)
Copy)as(Locals & Copied).
assert(TmpStart:has_word entry(strlit "tmp")tmp).
{ unfold entry,has_word;cbn [set_var upd_locals set_locals locals].
rewrite FLOOKUP_UPDATE,Locals;exact Tmp. }
assert(Cv:code v=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Code). }
assert(Cu:code u=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)Cv). }
pose proof(arithmetic_read_only_sound _ (@no_reads_sound F)
polynomial_swap eq_refl u z None Cu Swap)as Clean.
pose proof(f_equal fst Clean)as Memory;change(memory z=memory u)in Memory.
change(memory z a=memory s a);rewrite Memory.
assert(Apart:forall i,i<13 ->outside_slot tmp a i).
{ intros i Index j Lane Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
rewrite(update_loop_other entry u tmp a Cv TmpStart Apart Loop).
exact(Copied a(or_intror(N.le_trans _ _ _ Room Above))).
Qed.
End Qz196b.

Module Qz196c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz2f6 Qz4 Qz1024 Qz1211 Qz1 Qz3 Qz5 Qz1218 Qz196b Qz318 Qz1232 Qz123f Qz82 Qz123d Qz123b Qz81 Qzfcf SiteEm Qze7a Qz17b.

Open Scope N_scope.
Local Opaque evaluate.

Definition inverse_prefix:=fst(split_sequence 9 initialized_body).
Definition inverse_outer_loop :=
match snd(split_sequence 9 initialized_body)with Seq p _=>p|_=>panLang.Skip end.
Definition inverse_post :=
match snd(split_sequence 9 initialized_body)with Seq _ p=>p|_=>panLang.Skip end.

Lemma inverse_split_at_allocations {F}(s:state 64 F):
evaluate(initialized_body,s)=
evaluate(Seq inverse_prefix(Seq inverse_outer_loop inverse_post),s).
Proof. exact(split_sequence_evaluate 9 initialized_body s). Qed.

Local Definition inverse_ranges:renv:=(strlit "d",384)::map(fun x=>(x,416))array_names.
Local Definition summarized(_:funname):bool:=true.
Local Definition ordinary(_:funname):bool:=false.
Local Definition no_span(_:funname):list(nat*N):=[].
Local Definition phase_wreq f args :=
if arithmetic_function 20 f then Some [] else wreq1 f args.
Local Definition phase_known f:bool:=arithmetic_function 20 f ||
memb f(map strlit["memzero";"memcpy";"heap_release"]).
Local Definition not_allocator f:=negb(bool_decide(f=strlit "alloc")).
Local Definition no_active_store p:bool:=
match p with Store dst _=>match ev_offset dst with Some _=>false|None=>true end|_=>true end.

Local Definition phase_check p:bool:=
chk summarized phase_wreq no_span ordinary [] [] inverse_ranges [] p &&
forallb phase_known(Qz1218.callees p) &&
forallb not_allocator(Qz1218.callees p) &&
forallb(fun q=>handler_resumes q && no_active_store q)(Qz1218.subs p) &&
checked_writes p.
Local Example inverse_prefix_checked:phase_check inverse_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Local Example inverse_post_checked:phase_check inverse_post=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1010 Qz101e Qz31e Qze1 Qz1233 Qz17a Qz55.

Local Opaque guest_table inverse_prefix inverse_post.

Local Lemma phase_ranges {F}(s:state 64 F) out:
(forall key,In key array_names ->polynomial_room s key) ->
has_word s(strlit "d")out ->w2n out+384<=scratchStart ->
okH scratchStart inverse_ranges s.
Proof.
intros Rooms D Output key size ptr [Item|Item] Read.
- injection Item as <- <-;unfold has_word in D;rewrite D in Read;injection Read as <-;exact Output.
- apply in_map_iff in Item as(name & Eq & Member).
injection Eq as <- <-.
destruct(Rooms name Member)as(base & Has & _ & Fits & _).
unfold has_word in Has;rewrite Has in Read;injection Read as <-;exact Fits.
Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Lemma checked_inverse_phase_keeps_cell {F} root(start:state 64 F) a:
code start=guest_table ->phase_check root=true ->
okH scratchStart inverse_ranges start ->scratchStart<=w2n a ->
cell_post a root start.
Proof.
intros Code Check Input Above.
unfold phase_check in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((Body & Calls) & NoAlloc) & Sites) & Writes).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
assert(Alloc:forall y sh args tail s,
lreach root start(DecCall y sh(strlit "alloc")args tail)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tail s At.
pose proof(calls_callees root (DecCall y sh(strlit "alloc")args tail)
(strlit "alloc")args(lreach_sub _ _ _ _ At)(conj eq_refl eq_refl))as Has.
pose proof(proj1(forallb_forall _ _)NoAlloc _ Has)as Bad;discriminate Bad. }
assert(Globals:forall p s,lreach root start p s ->okG scratchStart [] s).
{ intros p s _ key size ptr Member _;contradiction. }
assert(Shape:sok [] start)by(intros key shape Eq;discriminate Eq).
assert(ReachedCheck:forall p s,lreach root start p s ->
exists se env ix,chk summarized phase_wreq no_span ordinary [] se env ix p=true /\
okH scratchStart env s /\okIx ix s /\sok se s).
{ intros p s At.
exact(chk_sound summarized phase_wreq no_span ordinary [] scratchStart root start
Code Hd (N.le_refl _)Alloc Globals [] inverse_ranges [] p s
Body Input(okIx_nil start)Shape At). }
assert(Run:forall x:prog 64*state 64 F,
lreach root start(fst x)(snd x) ->cell_post a(fst x)(snd x)).
{ induction x as[[p s] IH] using(well_founded_induction eval_lt_wf).
cbn[fst snd];intro At.
assert(Cs:code s=guest_table)by exact(lreach_code root start p s Code At).
pose proof(lreach_sub _ _ _ _ At)as Member.
pose proof(proj1(forallb_forall _ _)Sites p Member)as CheckedSite.
apply andb_true_iff in CheckedSite as(Handlers & Ordinary).
destruct(ReachedCheck p s At)as(se & env & ix & Valid & Room & Indices & Shapes).
refine(resumable_memory_step a p s
(reached_checked _ _ _ _ Code Writes(lreach_reached _ _ _ _ At))Handlers _ _ _).
- destruct p;try exact Logic.I.
+ intros dst v Address Value.
cbn[no_active_store]in Ordinary;destruct(ev_offset e)as[offset|]eqn:Place;[discriminate Ordinary|].
apply misses_below.
exact(N.le_trans _ _ _
(store_site summarized phase_wreq no_span ordinary [] scratchStart se env ix e e0
s dst v Hd Valid Place Room Indices(Globals _ _ At)Shapes Address Value)Above).
+ intros dst Address Eq;apply(f_equal w2n)in Eq.
unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n a=w2n dst/8*8)in Eq.
pose proof(byte_site summarized phase_wreq no_span ordinary [] scratchStart se env ix e e0
s dst Hd Valid Room Indices(Globals _ _ At)Address);lia.
- intros q t Step.
exact(IH(q,t)(child_decreases _ _ _ _(lchild_child _ _ _ _ Step)) (lrs _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
pose proof(proj1(forallb_forall _ _)Calls f(calls_callees _ _ _ _ Member Here))as Known.
unfold phase_known in Known;destruct(arithmetic_function 20 f)eqn:Arithmetic.
+ intros r t Eval _.
destruct Entry as(vs & Args & Lookup & Tick);rewrite Cs in Lookup.
pose proof(@arithmetic_functions_sound F 20 f Arithmetic vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Cs Eval)as Same.
exact(f_equal(fun x=>fst x a)Same).
+ change(memb f (map strlit ["memzero";"memcpy";"heap_release"])=true)in Known;apply memb_in in Known.
destruct(wcall_site summarized phase_wreq no_span ordinary [] scratchStart env ix f args s
Hd(callok_of summarized phase_wreq no_span ordinary [] se env ix p f args Valid Here)
eq_refl Room Indices(Globals _ _ At))as(rs & Need & Fits).
unfold phase_wreq in Need;rewrite Arithmetic in Need.
destruct Known as[<-|[<-|[<-|[]]]].
* apply(invocation_cell_from_stores s _ args body ls rt a Cs Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Cs Entry
Need Fits scratch_word a Above).
* apply(invocation_cell_from_stores s _ args body ls rt a Cs Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Cs Entry
Need Fits scratch_word a Above).
* intros r t Eval _.
exact(heap_helper_keeps_cell s t (strlit "heap_release") args body ls rt r Cs eq_refl Entry Eval a). }
exact(Run(root,start)(lr0 _ _)).
Qed.

Theorem inverse_fixed_phase_keeps_cell {F} p(s:state 64 F) out a:
p=inverse_prefix \/p=inverse_post ->
code s=guest_table ->
(forall key,In key array_names ->polynomial_room s key) ->
has_word s(strlit "d")out ->w2n out+384<=scratchStart ->
scratchStart<=w2n a ->
cell_post a p s.
Proof.
intros Phase Code Rooms D Out Above.
assert(Check:phase_check p=true).
{ destruct Phase as[->| ->];[exact inverse_prefix_checked|exact inverse_post_checked]. }
exact(checked_inverse_phase_keeps_cell p s a Code Check (phase_ranges s out Rooms D Out)Above).
Qed.
End Qz196c.

Module Qz196d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Parameters SourceSemantics.
Import Qz139 Qz146 Qz138 Qz40 Qz1c Qzdb Qz109 Qz134 Qz82 Qz56 Qz55 Qz122 Qz51 Qz1 Qz3 Qz5 Qz2ec Qz12d Qz196b Qz2f6 Qz2f5 Qz18 Qz42 Qz41 Qz137 Qz135 Qz12b Qzf0 Qz68 Qz21e.
Import extra.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma resuming_local_binding {F} name sh f es p(s t:state 64 F) r:
resumes r ->evaluate(DecCall name sh f es p,s)=(r,t) ->
exists vs b ls rt val z u,
extra.OPT_MMAP(eval s)es=Some vs /\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(r,u) /\
t=leave_local s u name.
Proof.
intro Flow;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|intros[= <- _];contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|intros[= <- _];contradiction].
destruct(clock s=?0);[intros[= <- _];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];
try solve[intros [= <- _];contradiction].
destruct(_&&_)%bool eqn:Typed;[|intros [= <- _];contradiction].
apply andb_true_iff in Typed as[Value Result];apply bool_decide_spec in Value.
destruct(evaluate(p,_))as[outcome u]eqn:U.
intros[= <- <-];exists vs,b,ls,rt,v,z,u;auto 8.
Qed.

Local Lemma quad_number v : shape_of v=quad_shape -> exists n,number v n.
Proof.
destruct v as[w|xs|nm xs];try discriminate.
destruct xs as[|a[|b[|c[|d[|q tl]]]]];try discriminate.
intros Eq;change(Comb(map shape_of[a;b;c;d])=quad_shape)in Eq.
injection Eq as A B C D.
destruct a,b,c,d;try discriminate.
destruct w,w0,w1,w2;eexists;do 4 eexists;split;reflexivity.
Qed.

Local Lemma quotient_store_keeps_high {F}(s t:state 64 F) q d n cf x a:
has_word s(strlit "q")q ->has_word s(strlit "d0")(n2w d) ->
has_word s(strlit "d1")(n2w n) ->n<=d<13 ->
FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf x ->
w2n q+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(Store quotient_address(Var Local(strlit "cf")),s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Q D Nn Bound V (w0 & w1 & w2 & w3 & -> & Num) Room Above StoreRun.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with((d-n)+n)at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s quotient_address=Some(ValWord(q+n2w(32*(d-n)))%w)).
{ cbn[quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change(Some(ValWord(q+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=
Some(ValWord(q+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
rewrite(store_coefficient_effect s t quotient_address(Var Local(strlit "cf"))
q (32*(d-n)) w0 w1 w2 w3 At V StoreRun a).
assert(Apart:outside_slot q a(d-n)).
{ intros j J Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia).
lia. }
cbn[limb_writes written_value].
assert(A0:=Apart 0 ltac:(lia));rewrite N.add_0_r in A0.
assert(A1:=Apart 1 ltac:(lia));assert(A2:=Apart 2 ltac:(lia));assert(A3:=Apart 3 ltac:(lia)).
change(8*1)with 8 in A1;change(8*2)with 16 in A2;change(8*3)with 24 in A3.
repeat rewrite <-N.add_assoc.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P);[contradiction|]end.
reflexivity.
Qed.

Local Lemma assigned_division_index {F}(s t:state 64 F) base:
code s=guest_table ->has_word s(strlit "r0")base ->accessible_coefficients s base ->
evaluate(degree_call(strlit "r0"),s)=(None,t) ->
exists fuel,division_index t base fuel.
Proof.
intros Code Base Access Run.
destruct(assigned_degree s t _ base Code Base Access Run)as(v & Locals & Mem & Known).
assert(Val:FLOOKUP(locals t)(strlit "d0")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Known as[(-> & _)|(d & D & -> & _ & Above)].
- exists 0;left;auto.
- exists(d+1);right;exists d;repeat split;try assumption.
unfold zero_suffix,coefficient_cell in *;rewrite Mem;exact Above.
Qed.

Theorem division_iteration_keeps_high {F}(s t:state 64 F) dst src qb d n a:
mapped s ->has_word s(strlit "r0")dst ->has_word s(strlit "r1")src ->
has_word s(strlit "q")qb ->has_word s(strlit "d0")(n2w d) ->
has_word s(strlit "d1")(n2w n) ->n<=d<13 ->
polynomial_region dst ->w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(division_iteration,s)=(None,t) ->
memory t a=memory s a /\exists fuel,division_index t dst fuel.
Proof.
intros Map R0 R1 Q D0 D1 Degree Room Qroom Above Run.
pose proof(proj1 Map)as Code.
destruct(normal_decl _ _ _ _ _ _ Run)as(top & lead & _ & Bind & ->).
set(st:=set_var(strlit "top")top s)in *.
destruct(resuming_local_binding _ _ _ _ _ _ _ None Logic.I Bind)
as(vs & body & ls & rt & cf & z & finish & Args & Lookup & Mul & Shape & Tail & ->).
destruct(quad_number cf Shape)as(x & Number).
assert(MulMemory:memory z=memory s).
{ change(code st)with(code s)in Lookup;rewrite Code in Lookup.
exact(f_equal fst ((proj1(@fq_arithmetic_frames F)) _ _ _ _ Lookup
(set_locals ls(dec_clock st))z _ Code Mul)). }
set(sc:=set_var(strlit "cf")cf(set_locals(locals st)z))in *.
destruct(seq_done _ _ _ _ Tail)as(mid & StoreRun & Rest).
assert(Locals:has_word sc(strlit "q")qb /\has_word sc(strlit "d0")(n2w d) /\
has_word sc(strlit "d1")(n2w n) /\FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locals as(Qc & Dc & Nc & Cf).
pose proof(quotient_store_keeps_high sc mid qb d n cf x a Qc Dc Nc Degree Cf Number
Qroom Above StoreRun)as StoreMemory.
destruct(Qz51.store_keeps_bindings _ _ _ _ StoreRun)as(Lm & _).
assert(Cm:code mid=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ StoreRun)
(eq_trans(evaluate_code_invariant _ _ _ _ Mul)Code)). }
assert(Slots:has_word mid(strlit "r0")dst /\has_word mid(strlit "r1")src /\
has_word mid(strlit "d0")(n2w d) /\has_word mid(strlit "d1")(n2w n) /\
local_number mid(strlit "cf")x).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn[locals set_var set_locals].
rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as(M0 & M1 & Md & Mn & Mx).
destruct(seq_done _ _ _ _ Rest)as(u & Reduce & Scan).
destruct(submul_call_entry mid u dst src d n x Cm M0 M1 Md Mn (proj1 Degree)Mx Reduce)
as(en & last & ret & SubArgs & Db & EnMem & Sub & UMem & UL).
destruct SubArgs as(EnCode & EnDst & _ & Sh & _).
pose proof(polynomial_submul_keeps_high_cell en last dst(d-n)n ret a EnCode EnDst Sh Db
ltac:(lia)(proj1(proj2 Room))Above Sub)as Reduced.
assert(U0:has_word u(strlit "r0")dst)by(unfold has_word;rewrite UL;exact M0).
assert(Um:mapped u).
{ exact(mapped_preserved _ _ _ _ Reduce(mapped_preserved _ _ _ _ StoreRun
(mapped_preserved _ _ _ _ Mul Map))). }
pose proof(polynomial_region_access u dst Um Room)as Access.
destruct(assigned_division_index u finish dst(proj1 Um)U0 Access Scan)as(fuel & Index).
destruct(assigned_degree u finish _ dst(proj1 Um)U0 Access Scan)as(_ & _ & Scanned & _).
split.
- change(memory finish a=memory s a).
rewrite Scanned,UMem,Reduced,EnMem,StoreMemory.
change(memory z a=memory s a);rewrite MulMemory;reflexivity.
- exists fuel;destruct Index as[Neg|(degree & Cap & Rank & Word & TailZero)].
+ left;destruct Neg as(-> & Word);split;[reflexivity|].
apply leave_word;[discriminate|apply leave_word;[discriminate|exact Word]].
+ right;exists degree;repeat split;try assumption.
apply leave_word;[discriminate|apply leave_word;[discriminate|exact Word]].
Qed.

Import Qzfcf.

Lemma returning_while_frame {F} g body P (s t:state 64 F) a:
(forall (u v:state 64 F) flag r,
P u ->eval u g=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(body,dec_clock u)=(r,v) ->
resumes r ->P v /\memory v a=memory u a) ->
P s ->evaluate(While g body,s)=(None,t) ->
P t /\memory t a=memory s a.
Proof.
intros Step;remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Start Run;subst fuel;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[flag]|xs|nm xs]|]eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(flag=n2w 0)))eqn:Active;[|injection Run as <-;auto].
apply Bool.negb_true_iff in Active.
assert(Nonzero:flag<>n2w 0).
{ intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence. }
destruct(clock s=?0)eqn:Live;[discriminate Run|apply N.eqb_neq in Live].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[res|]u]eqn:Body;[destruct res|];try discriminate Run.
all:try solve[injection Run as <-;exact(Step s u flag _ Start Guard Nonzero Body Logic.I)].
all:destruct(Step s u flag _ Start Guard Nonzero Body Logic.I)as(Next & Mem).
all:rewrite <-Mem;apply(IH(clock u));try exact eq_refl;try exact Run;try exact Next.
all:pose proof(evaluate_clock _ _ _ _ Body)as Spent;cbn[clock dec_clock set_clock]in Spent;lia.
Qed.

Lemma division_keeps_polynomial_rooms {F}(s t:state 64 F):
(forall key,In key array_names ->polynomial_room s key) ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
forall key,In key array_names ->polynomial_room t key.
Proof.
intros Rooms Run key Member;destruct(Rooms key Member)as(base & Bound & Span).
assert(Check:framed key (While division_guard division_iteration)=true).
{ cbn[array_names map In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
reflexivity. }
exists base;split;[|exact Span].
unfold has_word in *;rewrite(framed_sound key _ Check _ _ _ Run Logic.I);exact Bound.
Qed.


Definition division_counter {F}(s:state 64 F):Prop:=
has_word s(strlit "d0")(n2w 0-n2w 1)%w \/
exists d,d<13 /\has_word s(strlit "d0")(n2w d).

Local Lemma division_counter_taken {F}(s:state 64 F)n flag:
n<13 ->division_counter s ->has_word s(strlit "d1")(n2w n) ->
eval s division_guard=Some(ValWord flag) ->flag<>n2w 0 ->
exists d,n<=d<13 /\has_word s(strlit "d0")(n2w d).
Proof.
intros N [Neg|(d & D & Word)] Nn Guard Nonzero.
- rewrite(sentinel_guard s n N Neg Nn)in Guard;injection Guard as Same;subst flag;contradiction.
- rewrite(small_signed_guard s d n D N Word Nn)in Guard.
destruct(N.leb_spec n d)as[L|H];[exists d;auto|injection Guard as Same;subst flag;contradiction].
Qed.

Local Lemma division_index_counter {F}(s:state 64 F) dst fuel:
division_index s dst fuel ->division_counter s.
Proof. intros[(_ & Word)|(d & D & _ & Word & _)];[left;exact Word|right;exists d;auto]. Qed.

Theorem division_loop_keeps_high {F}(s t:state 64 F) dst src qb n a:
mapped s ->has_word s(strlit "r0")dst ->has_word s(strlit "r1")src ->
has_word s(strlit "q")qb ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->polynomial_region dst ->
w2n qb+416<=scratchStart ->scratchStart<=w2n a ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map R0 R1 Q D1 N Index Span Room Above Run.
set(P:=fun(u:state 64 F)=>mapped u /\has_word u(strlit "r0")dst /\
has_word u(strlit "r1")src /\has_word u(strlit "q")qb /\
has_word u(strlit "d1")(n2w n) /\division_counter u).
refine(proj2(returning_while_frame _ _ P s t a _ (conj Map(conj R0(conj R1(conj Q(conj D1 Index)))))Run)).
intros u v flag r (M & Dr & Sr & Qr & Nr & I) G Active Body Res.
assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction;
exact(False_rect _(falls_through_sound division_iteration eq_refl (dec_clock u) v _ Body)). }
subst r.
destruct(division_counter_taken u n flag N I Nr G Active)as(d & Degree & D).
destruct(division_iteration_keeps_high(dec_clock u)v dst src qb d n a
M Dr Sr Qr D Nr Degree Span Room Above Body)as(Mem & (fuel & New)).
refine(conj (conj(mapped_preserved _ _ _ _ Body M)_) Mem).
unfold has_word in *;repeat split;try exact(division_index_counter v dst fuel New);
match goal with |-FLOOKUP _ ?key=_=>
rewrite(framed_sound key division_iteration eq_refl _ _ _ Body Logic.I);assumption end.
Qed.
End Qz196d.

Module Qz196e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2fa Qz2ae Qz221 Qz2a7 Qz2f8 Qz2f9 Qz21f Qz196d Qz196b Qz196c Qz2f6 Qz2f5 Qz139 Qz1bf Qz42 Qz1 Qz5 Qz3 Qz18 Qz138 Qz40 Qz1c Qzdd Qzdb Qz82 Qz5c7 Qz55 Qz56 Qz17a Qz51 Qz137 Qz8f.
Import extra.

Open Scope N_scope.
Local Opaque evaluate.

Definition inverse_locals {F}(s:state 64 F) out:Prop:=
has_word s(strlit "d")out /\forall key,In key array_names ->polynomial_room s key.
Local Definition inverse_key key:=key=strlit "d" \/In key array_names.

Local Ltac array_name:=cbn[array_names map In];auto 8.
Local Definition inverse_keyb key:bool:=
existsb(fun candidate=>bool_decide(key=candidate))(strlit "d"::array_names).
Local Lemma inverse_key_absent key:inverse_keyb key=false ->~inverse_key key.
Proof.
intros Absent Member.
assert(Yes:inverse_keyb key=true).
{ unfold inverse_keyb;apply existsb_exists;exists key;split.
- destruct Member as[->|InArray];[left;reflexivity|right;exact InArray].
- apply bool_decide_spec;reflexivity. }
congruence.
Qed.
Local Ltac missing_inverse_key:=apply inverse_key_absent;vm_compute;reflexivity.

Local Lemma inverse_locals_same {F}(s t:state 64 F) out:
inverse_locals s out ->
(forall key,inverse_key key ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
inverse_locals t out.
Proof.
intros(D & Rooms) Same;split.
- unfold has_word in *;rewrite Same by(left;reflexivity);exact D.
- intros key Member;destruct(Rooms key Member)as(base & Word & Room).
exists base;split;[|exact Room];unfold has_word in *;rewrite Same by(right;exact Member);exact Word.
Qed.

Local Lemma inverse_locals_bind {F}(s u:state 64 F) out key value:
~inverse_key key ->inverse_locals s out ->
inverse_locals(set_var key value(set_locals(locals s)u))out.
Proof.
intros Temp Slots;apply(inverse_locals_same s _ out Slots);intros k K.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Lemma inverse_locals_leave {F}(s t:state 64 F) out key:
~inverse_key key ->inverse_locals t out ->inverse_locals(leave_local s t key)out.
Proof.
intros Temp Slots;apply(inverse_locals_same t _ out Slots);intros k K.
cbn[leave_local set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[->|D];[contradiction|reflexivity].
Qed.

Local Example degree_decl:
FLOOKUP guest_table(strlit "fq_poly_deg")=
Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma polynomial_degree_bind {F} key src tail(s t:state 64 F) base r:
mapped s ->has_word s src base ->polynomial_region base ->resumes r ->
evaluate(degree_bind key src tail,s)=(r,t) ->
exists v en finish,known_degree s base v /\memory en=memory s /\mapped en /\
locals en=locals s |+ (key,v) /\evaluate(tail,en)=(r,finish) /\t=leave_local s finish key /\
(forall out,~inverse_key key ->inverse_locals s out ->inverse_locals en out).
Proof.
intros Map Ptr Room Flow Run.
destruct(resuming_local_binding _ _ _ _ _ _ _ r Flow Run)
as(vs & body & ls & rt & val & z & finish & Args & Lookup & Read & _ & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
pose proof(proj1 Map)as Code.
unfold lookup_code in Lookup;rewrite Code,degree_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(polynomial_region_access s base Map Room)as Access.
pose proof(fq_degree_exact callee z base val Code eq_refl eq_refl Access Read)as Degree.
pose proof(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 2)
(function_body guestFn_fq_poly_deg) eq_refl callee z _ Code Read))as Mem.
exists val,(set_var key val(set_locals(locals s)z)),finish.
split;[exact Degree|split;[exact Mem|split]].
- exact(mapped_preserved _ _ _ _ Read Map).
- refine(conj eq_refl(conj Tail(conj eq_refl _))).
intros out Temp Locals;exact(inverse_locals_bind s z out key val Temp Locals).
Qed.

Local Lemma degree_guard_unchanged {F}(s t:state 64 F)r:
evaluate(degree_guard,s)=(r,t) ->r=None /\t=s \/r=Some panSem.Break /\t=s \/~resumes r.
Proof.
unfold degree_guard;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s _)as[[[w]| | ]|];try solve[intros[= <- _];right;right;exact(fun H=>H)].
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];
intros[= <- <-];auto.
Qed.

Local Lemma clear_quotient_keeps_high {F}(s t:state 64 F)q a:
code s=guest_table ->has_word s(strlit "q")q ->polynomial_region q ->
scratchStart<=w2n a ->evaluate(clear_quotient,s)=(None,t) ->
locals t=locals s /\memory t a=memory s a.
Proof.
intros Code Q (_ & Room & Align) Above Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(vs & body & ls & rt & val & z & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Q in Args;injection Args as <-.
destruct(clear_word_call s z 416 q body ls rt val ltac:(vm_compute;reflexivity)
eq_refl Code Look Align ltac:(unfold scratchStart in Room;
change(dimword 64)with 18446744073709551616;lia) Body)as(_ & Mem).
split;[reflexivity|apply Mem;right;exact(N.le_trans _ _ _ Room Above)].
Qed.

Local Lemma reduction_and_rotation_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->scratchStart<=w2n a ->
evaluate(reduce_then_rotate,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Index Above Run.
destruct(seq_done _ _ _ _ Run)as(u & Div & Rot).
destruct Slots as(D & Rooms).
destruct(Rooms(strlit "r0")ltac:(array_name))as(dst & R0 & Dst).
destruct(Rooms(strlit "r1")ltac:(array_name))as(src & R1 & Src).
destruct(Rooms(strlit "q")ltac:(array_name))as(q & Q & Qroom).
pose proof(division_loop_keeps_high s u dst src q n a Map R0 R1 Q D1 Cap Index Dst
(proj1(proj2 Qroom))Above Div)as Division.
pose proof(division_keeps_polynomial_rooms s u Rooms Div)as U.
destruct(U(strlit "tmp")ltac:(array_name))as(tmp & Tmp & TmpRoom).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map))as Cu.
pose proof(rotation_keeps_high_cell u t tmp a Cu Tmp(proj1(proj2 TmpRoom))Above Rot)as Rotation.
refine(conj(conj _ (rotation_keeps_polynomial_rooms u t Cu U Rot))(eq_trans Rotation Division)).
unfold has_word in *.
rewrite(framed_sound (strlit "d") rotate_after_division eq_refl _ _ _ Rot Logic.I).
rewrite(framed_sound (strlit "d") (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I).
exact D.
Qed.

Local Lemma inverse_lead_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->division_counter s ->scratchStart<=w2n a ->
evaluate(read_lead,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Counter Above Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(lead & v & _ & Bind & ->).
set(with_lead:=set_var(strlit "lead")lead s)in *.
destruct(normal_bind _ _ _ _ _ _ _ Bind)
as(vs & body & ls & rt & inv & z & finish & _ & Lookup & Read & Tail & ->).
pose proof(proj1 Map)as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=
Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))).
{ vm_compute;reflexivity. }
unfold lookup_code in Lookup;change(code with_lead)with(code s)in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(callee:=st)in Read end.
pose proof(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9)
(function_body guestFn_fq_inv) inverse_data callee z _ Code Read))as Mem.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(MapE:mapped en)by exact(mapped_preserved _ _ _ _ Read Map).
assert(SlotsE:inverse_locals en out).
{ refine(inverse_locals_bind with_lead z out (strlit "linv") inv _ _).
- missing_inverse_key.
- exact(inverse_locals_bind s s out (strlit "lead")lead ltac:(missing_inverse_key)Slots). }
assert(D1E:has_word en(strlit "d1")(n2w n)).
{ unfold en,with_lead,has_word in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact D1. }
assert(IndexE:division_counter en).
{ unfold division_counter,has_word in *;unfold en,with_lead;cbn[set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Counter. }
destruct(reduction_and_rotation_frame en finish out n a MapE SlotsE D1E Cap IndexE Above Tail)
as(Final & Rotate).
split.
- apply inverse_locals_leave;[missing_inverse_key|].
apply inverse_locals_leave;[missing_inverse_key|exact Final].
- change(memory finish a=memory s a);rewrite Rotate.
change(memory z=memory s)in Mem.
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.

Local Lemma dividend_scan_frame {F}(s t:state 64 F)out n a:
mapped s ->inverse_locals s out ->has_word s(strlit "d1")(n2w n) ->
n<13 ->scratchStart<=w2n a ->evaluate(dividend_scan,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots D1 Cap Above Run.
destruct((proj2 Slots)(strlit "r0")ltac:(array_name))as(dst & Dst & Room).
destruct(polynomial_degree_bind _ _ _ s t dst None Map Dst Room Logic.I Run)
as(v & en & final & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
destruct(seq_done _ _ _ _ Tail)as(u & Clear & Lead).
destruct((proj2 SlotsE)(strlit "q")ltac:(array_name))as(q & Q & Qroom).
destruct(clear_quotient_keeps_high en u q a (proj1 MapE)Q Qroom Above Clear)as(Lu & Low).
assert(Counter:division_counter u).
{ unfold division_counter,has_word;rewrite Lu,Locals,FLOOKUP_UPDATE.
destruct Degree as[(-> & _)|(d & D & -> & _)];[left;reflexivity|right;exists d;auto]. }
assert(D1U:has_word u(strlit "d1")(n2w n)).
{ unfold has_word in *;rewrite Lu,Locals,FLOOKUP_UPDATE;exact D1. }
assert(SlotsU:inverse_locals u out).
{ apply(inverse_locals_same en u out SlotsE);intro key;rewrite Lu;auto. }
destruct(inverse_lead_frame u final out n a
(mapped_preserved _ _ _ _ Clear MapE)SlotsU D1U Cap Counter Above Lead)as(Done & Rest).
split;[apply inverse_locals_leave;[missing_inverse_key|exact Done]|].
change(memory final a=memory s a);rewrite Rest,Low,Mem;reflexivity.
Qed.

Theorem euclid_pass_preserves_layout {F}(s t:state 64 F)r out a:
mapped s ->inverse_locals s out ->scratchStart<=w2n a ->
evaluate(euclid_pass,s)=(r,t) ->resumes r ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Slots Above Run Flow.
destruct((proj2 Slots)(strlit "r1")ltac:(array_name))as(base & Ptr & Room).
rewrite pass_scan_shape in Run.
destruct(polynomial_degree_bind _ _ _ s t base r Map Ptr Room Flow Run)
as(v & en & finish & Degree & Mem & MapE & Locals & Tail & -> & SlotsE).
specialize(SlotsE out ltac:(missing_inverse_key)Slots).
assert(TailProof:inverse_locals finish out /\memory finish a=memory en a).
{ rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(degree_guard,en))as[guard u]eqn:Guard.
destruct(degree_guard_unchanged en u guard Guard)as[(-> & ->)|[(-> & ->)|Bad]].
- assert(Normal:r=None).
{ destruct r as[r|];[|reflexivity];destruct r;try contradiction.
- exact(False_rect _(closed_break_sound dividend_scan eq_refl _ _ Tail)).
- exact(False_rect _(pass_cont_free _ _ _ Run)). }
subst r.
assert(Word:FLOOKUP(locals en)(strlit "d1")=Some v)by(rewrite Locals,FLOOKUP_UPDATE;reflexivity).
destruct Degree as[(-> & _)|(n & Cap & -> & _)].
+ exact(False_rect _(guard_rejects_empty en en Word Guard)).
+ exact(dividend_scan_frame en finish out n a MapE SlotsE Word Cap Above Tail).
- injection Tail as <- <-;auto.
- destruct guard;[injection Tail as <- _;contradiction|exact(False_rect _(Bad Logic.I))]. }
destruct TailProof as(Final & Kept).
split;[apply inverse_locals_leave;[missing_inverse_key|exact Final]|].
change(memory finish a=memory s a);rewrite Kept,Mem;reflexivity.
Qed.

Theorem euclid_outer_preserves_layout {F}(s t:state 64 F)out a:
mapped s ->inverse_locals s out ->scratchStart<=w2n a ->
evaluate(euclid_outer,s)=(None,t) ->
inverse_locals t out /\memory t a=memory s a.
Proof.
intros Map Locals Above Run.
assert(Step:forall (u v:state 64 F) flag r,mapped u /\inverse_locals u out ->
eval u euclid_guard=Some(ValWord flag) ->flag<>n2w 0 ->
evaluate(euclid_pass,dec_clock u)=(r,v) ->resumes r ->
(mapped v /\inverse_locals v out) /\memory v a=memory u a).
{ intros u v flag r (M & Slots) _ _ Body Flow.
destruct(euclid_pass_preserves_layout(dec_clock u)v r out a M Slots Above Body Flow)as(Next & Mem).
exact(conj(conj(mapped_preserved _ _ _ _ Body M)Next)Mem). }
destruct(returning_while_frame euclid_guard euclid_pass
(fun u=>mapped u /\inverse_locals u out) s t a Step (conj Map Locals)Run)
as((_ & Slots) & Keep);exact(conj Slots Keep).
Qed.
End Qz196e.

Module Qz196f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2f6 Qz2f5 Qz196b Qz197 Qz2f2 Qz4f Qz2ef Qz18 Qz1 Qz5 Qz3 Qz40.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma return_scoped_binding {F} key sh f args tail(s t:state 64 F)ret:
evaluate(DecCall key sh f args tail,s)=(Some(panSem.Return ret),t) ->
exists vs body ls rt v z finish,
extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(body,(ls,rt)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var key v(set_locals(locals s)z))=(Some(panSem.Return ret),finish) /\
t=leave_local s finish key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(body,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate].
destruct(evaluate(tail,_))as[r finish]eqn:T.
intros[= -> <-];exists vs,body,ls,rt,v,z,finish;auto.
Qed.

Local Example alloc_decl:FLOOKUP guest_table(strlit "alloc")=
Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Definition array_cursor {F}(s:state 64 F)hp i:Prop:=
mapped s /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(array_base hp i)) /\
valid_heap_mark(array_base hp i) /\w2n(array_base hp i)=w2n hp+416*i.

Local Lemma array_alloc_next {F}(s t:state 64 F)hp i body ls rt val key:
array_cursor s hp i ->
lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) ->
let en:=set_var key val(set_locals(locals s)t)in
val=ValWord(array_base hp i) /\array_cursor en hp(i+1) /\memory en=memory s.
Proof.
intros(Map & Ptr & (Low & High & Align) & Offset) Lookup Run en.
pose proof(proj1 Map)as Code;rewrite Code in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_decl Lookup)as(n & Eq & Arg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s))t (n2w 416)val Code Arg Run)
as(old & Old & Room & Fit & Value & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Old.
rewrite Ptr in Old;injection Old as <-.
pose proof(next_polynomial_heap(array_base hp i)Align High)as Next.
change(w2n(heap_next(array_base hp i)(n2w 416))<=scratchStart)in Fit.
assert(Add:heap_next(array_base hp i)(n2w 416)=array_base hp(i+1)).
{ apply word_eq_w2n;rewrite Next,Offset,array_base_value;[lia|].
rewrite Next,Offset in Fit;unfold scratchStart in Fit.
change(dimword 64)with 18446744073709551616;lia. }
split;[exact Value|split;[|exact Mem]].
split;[exact(mapped_preserved _ _ _ _ Run Map)|].
split.
- change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(array_base hp(i+1)))).
rewrite G,FLOOKUP_UPDATE,Add;reflexivity.
- split.
+ split;[rewrite <-Add,Next;lia|split;[rewrite <-Add;exact Fit|]].
rewrite <-Add;unfold heap_next;apply aligned_align.
+ rewrite <-Add,Next,Offset;lia.
Qed.

Local Lemma allocated_tail {F} names tail hp i(s t:state 64 F)ret:
array_cursor s hp i ->evaluate(alloc_prefix names tail,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,array_cursor en hp(i+N.of_nat(length names)) /\
locals en=bind_arrays hp i names(locals s) /\memory en=memory s /\
evaluate(tail,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
revert i s t;induction names as[|key names IH];intros i s t Entry Run.
- exists s,t;rewrite N.add_0_r;auto.
- destruct(return_scoped_binding _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & val & z & last & Args & Lookup & Alloc & Tail & ->).
injection Args as <-.
destruct(array_alloc_next s z hp i body ls rt val key Entry Lookup Alloc)
as(-> & New & Same).
destruct(IH _ _ _ New Tail)as(en & finish & Cursor & Locals & Before & End & After).
exists en,finish;split.
+ change(length(key::names))with(S(length names));rewrite Nat2N.inj_succ.
replace(i+N.succ(N.of_nat(length names)))with(i+1+N.of_nat(length names))by lia;exact Cursor.
+ exact(conj Locals(conj(eq_trans Before Same)(conj End After))).
Qed.

Theorem returning_inverse_allocated_tail {F}(s t:state 64 F)ret out:
mapped s ->heap_in_range s ->has_word s(strlit "d")out ->
evaluate(function_body guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
exists en finish:state 64 F,
mapped en /\(forall key,In key array_names ->polynomial_room en key) /\
has_word en(strlit "d")out /\memory en=memory s /\
evaluate(initialized_body,en)=(Some(panSem.Return ret),finish) /\memory t=memory finish.
Proof.
intros Map(hp & Ptr & Bounds)Out Run;rewrite checked_allocation_prefix in Run.
destruct(return_scoped_binding _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & mark & z & last & Args & Lookup & Mark & Tail & ->).
injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 Map),heap_mark_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
unfold function_body in Mark;cbn[guestFn_heap_mark body]in Mark.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Mark.
rewrite Ptr in Mark;destruct(_<=?_)in Mark;[injection Mark as <- <-|discriminate Mark].
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
assert(Entry:array_cursor start hp 0).
{ unfold array_cursor,array_base;change(416*0)with 0;rewrite(proj1 WORD_ADD_0),N.add_0_r;auto. }
destruct(allocated_tail array_names initialized_body hp 0 start last ret Entry Tail)
as(en & finish & (MapE & _ & (_ & Upper & _) & Offset) & Locals & Before & End & After).
assert(Space:inverse_space hp).
{ destruct Bounds as(Low & _ & Align);split;[exact Low|split;[|exact Align]].
rewrite Offset in Upper;exact Upper. }
exists en,finish;refine(conj MapE(conj _ (conj _ (conj Before(conj End After))))).
- intros key Member;apply In_nth_error in Member as(idx & Item).
exists(array_base hp(N.of_nat idx));split.
+ exact(six_bindings en hp _ Locals key idx Item).
+ assert(I:(idx<length array_names)%nat)by(apply nth_error_Some;rewrite Item;discriminate).
change((idx<6)%nat)in I;exact(inverse_region hp(N.of_nat idx)Space ltac:(lia)).
- unfold has_word in *;rewrite Locals.
unfold start;cbn[array_names map bind_arrays set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;exact Out.
Qed.
End Qz196f.

Module Qz1970.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2ac.
Import Qz2f6 Qz196b Qz196c Qz196e Qz2a7 Qz196f Qz2f2 Qz18 Qz455 Qz332 Qz1e Qz450 Qz23 Qz31e Qze1 Qze3 Qz1024 Qz42 Qz1 Qz5 Qz3 Qzc14 Qz8f Qze89 Qz123e Qz1232 Qz123d Qz81.

Open Scope N_scope.
Local Opaque evaluate.

Local Example outer_is_euclid:inverse_outer_loop=euclid_outer.
Proof. reflexivity. Qed.

Local Example inverse_prefix_preserves_slots:
forallb(fun k=>framed k inverse_prefix)(strlit "d"::array_names)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_prefix_no_ret:no_return inverse_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_outer_no_ret:no_return euclid_outer=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_quiet:evm_quiet_fn(strlit "fq12_inv")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example inverse_decl:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma inverse_initial_code input ctxt initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code initial=guest_table.
Proof. intro D;exact(evaluate_decls_functions _ guestAst initial D). Qed.

Local Opaque guest_table inverse_prefix inverse_post euclid_outer.

Local Lemma inverse_prefix_preserves_key {F}(s t:state 64 F) key:
In key(strlit "d"::array_names) ->evaluate(inverse_prefix,s)=(None,t) ->
FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
intros Member Run.
exact(framed_sound key inverse_prefix
(proj1(forallb_forall _ _)inverse_prefix_preserves_slots key Member) _ _ _ Run Logic.I).
Qed.

Theorem returning_pairing_inverse_frame {F}(s t:state 64 F) ret out a:
mapped s ->heap_in_range s ->has_word s(strlit "d")out ->
w2n out+384<=scratchStart ->scratchStart<=w2n a ->
evaluate(function_body guestFn_fq12_inv,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Arena D Dest Above Run.
destruct(returning_inverse_allocated_tail s t ret out Map Arena D Run)
as(en & last & MapE & Rooms & Dx & Before & Tail & Mem).
rewrite inverse_split_at_allocations,outer_is_euclid in Tail.
destruct(seq_return_after _ _ _ _ _
(fun u v w E=>no_return_sound(inverse_prefix,u)inverse_prefix_no_ret _ _ E w eq_refl)Tail)
as(mid & Prefix & LoopPost).
destruct(seq_return_after _ _ _ _ _
(fun u v w E=>no_return_sound(euclid_outer,u)inverse_outer_no_ret _ _ E w eq_refl)LoopPost)
as(after & Loop & Post).
assert(Slots:inverse_locals mid out).
{ split.
- unfold has_word in *;rewrite(inverse_prefix_preserves_key en mid(strlit "d")
(or_introl eq_refl)Prefix);exact Dx.
- intros key Member;destruct(Rooms key Member)as(base & Bound & Span).
exists base;split;[|exact Span].
unfold has_word in *;rewrite(inverse_prefix_preserves_key en mid key(or_intror Member)Prefix);exact Bound. }
assert(MapM:mapped mid)by exact(mapped_preserved _ _ _ _ Prefix MapE).
destruct(euclid_outer_preserves_layout mid after out a MapM Slots Above Loop)as((Da & Ra) & Kept).
assert(MapA:mapped after)by exact(mapped_preserved _ _ _ _ Loop MapM).
pose proof(inverse_fixed_phase_keeps_cell inverse_prefix en out a (or_introl eq_refl)
(proj1 MapE)Rooms Dx Dest Above None mid Prefix Logic.I)as Init.
pose proof(inverse_fixed_phase_keeps_cell inverse_post after out a (or_intror eq_refl)
(proj1 MapA)Ra Da Dest Above (Some(panSem.Return ret))last Post Logic.I)as Final.
rewrite Mem,Final,Kept,Init,Before;reflexivity.
Qed.

Theorem pairing_inverse_invocation_frame {F}(s:state 64 F) args body ls rt a:
mapped s ->heap_in_range s ->scratchStart<=w2n a ->
Qz81.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Map Arena Above Entry (dst & src & addr & -> & Addr & Fit) r t Run Flow.
pose proof(proj1 Map)as Code.
destruct(quiet_call_finishes_as_return s t (strlit "fq12_inv") _ body ls rt r
Code inverse_quiet Entry Run Flow)as(ret & ->).
destruct(checked_scalar_call_argument s (strlit "fq12_inv")[dst;src] body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & -> & Actual & Dest).
rewrite Addr in Actual;injection Actual as <-.
exact(returning_pairing_inverse_frame (set_locals ls(dec_clock s))t ret addr a Map Arena Dest Fit Above Run).
Qed.

Local Example inverse_heap_mark:
Qz332.heap_observer(function_body guestFn_fq12_inv)=true.
Proof. reflexivity. Qed.

Theorem initialized_inverse_invocation_frame input ctxt initial k p s args body ls rt a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)p s ->
calls_here p(strlit "fq12_inv")args ->scratchStart<=w2n a ->
code s=guest_table ->Qz81.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Decls Visit Called Above Code Entry Dest.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);exact(inverse_initial_code input ctxt initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
pose proof(Qz450.declaration_base _ _ _ Decls)as Base.
assert(Body:body=function_body guestFn_fq12_inv).
{ destruct(Dest)as(dst & src & addr & -> & _ & _).
destruct(checked_scalar_call_argument s (strlit "fq12_inv")[dst;src] body ls rt
_ _ _ 0%nat(strlit "d")dst Code Entry inverse_decl eq_refl eq_refl)as(w & Exact & _).
exact Exact. }
subst body.
assert(Entered:reached Qz1e.entry_call start(function_body guestFn_fq12_inv)(set_locals ls(dec_clock s))).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child p s _ args _ ls rt Called Entry)). }
pose proof(source_observer_heap start _ _ Map Base inverse_heap_mark Entered)as Cursor.
exact(pairing_inverse_invocation_frame s args _ ls rt a(path_mapped _ _ _ _ Map Visit)
Cursor Above Entry Dest).
Qed.
End Qz1970.

Module Qz1971.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz3e4 Qz17c Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz1024 Qz1218 Qz378 Qz473 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:
forallb(fun f=>memb f dispatch_cases)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_observed_cell input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz81.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz1e.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz1e.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1218.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_observed input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_observed input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz1e.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.

Theorem initialized_dispatch_keeps_cell input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz81.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros D At Call Entry Active Fr Above Outside.
exact (initialized_dispatch_keeps_observed_cell input ctxt initial k site caller args ls rt ev a r t
D At Call Entry Active Fr Above (or_introl Outside)).
Qed.
End Qz1971.

Module Qz1972.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz4a Qz1022 Qzc14 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

(* Check the entire width of each ev-relative store against the message pointer, log, deletion and access handles
   and the operand-stack base, height and capacity. Local declarations determine aggregate widths. *)
Fixpoint ev_stores_avoid_handles_log (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_handles_log se a && ev_stores_avoid_handles_log se b
|While _ b=>ev_stores_avoid_handles_log se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_log((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_log(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((24<=?w2n offset) && (w2n offset+8*count<=?88)) ||
((96<=?w2n offset) && (w2n offset+8*count<=?112)) ||
((120<=?w2n offset) && (w2n offset+8*count<=?136)) ||
((144<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_handles_step_log {F} p(s:state 64 F) q u se:
ev_stores_avoid_handles_log se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_handles_log se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_log]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_handles_at_log {F} root(start s:state 64 F) se p:
ev_stores_avoid_handles_log se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_handles_log se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_handles_step_log a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_handles_log {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_handles_log se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_handles_at_log root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_handles_log]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_handle_table_log:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_handles_log(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_handle_check_log {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz81.entry_call s f args body ls rt ->ev_stores_avoid_handles_log(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_log _
(Qze79.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz1239 Qzfc0.
Theorem precompile_handle_store_log {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(off=88 \/ off=136 \/ off=112) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(24<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=88) \/
(96<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=112) \/
(120<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=136) \/
(144<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_handles_log body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_handle_check_log caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_handles_log b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_handle_check_log s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz1972.

Module Qz1973.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1231 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

Import Qz123a Qz1239 Qz4a.
(* An observed word may be an access handle or an operand-stack field, or it
   may lie outside the active frame as in the original precompile summaries. *)
Import Qz1240 Qz1972.

(* The observed cells widened by the frame's log and deletion handles and message pointer. *)
Definition precompile_observed_cell_lh (ev a:word 64) :=
precompile_observed_cell ev a \/(exists off, (off=88 \/ off=136 \/ off=112) /\ a=(ev+n2w off)%w).

Theorem precompile_observed_store_lh {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_observed_cell_lh ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Old|(i & Off & ->)] Offset Address Value.
- exact (precompile_observed_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Old Offset Address Value).
- exact (precompile_handle_store_log caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_observed_cell_lh {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz81.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_observed_store_lh caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.

Import Qz1232 Qz123b Qz1211 Qz123c Qz123d Qz123e Qze89 Qz2ec Qzde Qz17b Qz17a Qzfcf SiteEm Qz81 Qz5 Qz3.

Import Qz123f.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_observed_cell_lh {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz81.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Old|(off & Handle & ->)].
{ exact (standard_helper_observed_cell s f args body ls rt ev a rs Code Standard Entry Active Record Above Old Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1973.

Module Qz1974.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1212 Qz122d Qz1960 Qz1211 Qz1024 Qz1220 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1963 Qz1973.
Local Example batch1_call_check_lh:
forallb(fun r=>checked_activation_calls isW1
(Qz1212.bodyof r)(rootS r)standard_precompile_helper)closed=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch4_call_check_lh:
checked_activation_calls isW3
(Qz1212.bodyof b2R)b2S standard_precompile_helper=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch1_portable_lh r:In r closed ->portable_precompile r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.

Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [b2S rootS].

Theorem initialized_batch1_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & _ & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ [] scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(closed_chk r Batch)
(okG0 r scratchStart en)(okH0 _ _)(sok0 _)(closed_fall r Batch)).
- exact(closed_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en
(rootS r)standard_precompile_helper b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.




Theorem initialized_batch4_whole_frame_observed_lh input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site b2R args ->
Qz81.entry_call caller b2R args(Qz1212.bodyof b2R)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz1212.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:portable_precompile b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller b2R args
(Qz1212.bodyof b2R)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW3 caller b2R args _ ls rt ev a Code Name Entry
Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qz1212.bodyof b2R)en
[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok)
(b4_HG scratchStart en (proj1 Map)Room)(okH4 _ _)(sok4 _)b4_fall).
- exact(closed4_byte scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW3 (Qz1212.bodyof b2R)en
b2S standard_precompile_helper b be p s f actual (proj1 Map)
batch4_call_check_lh At Called Summary)as Standard.
pose proof(portable_precompile_keeps_active caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed4_wcall scratchStart en (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qz1974.

Module Qz1975.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz122c Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d Qz1239 Qz123f Qz1241 Qz1232 Qzde Qz1964 Qz1238 Qz1218 Qz318 Qze3 Qze89 Qz123e Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz378 Qze7a Qz17a Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1965 Qz1973 Qz1974.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh (p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes_lh:
forallb(excluded_entry byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Definition signature_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "divmnu") || bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isW1 (Qz1212.bodyof r)(rootS r)
signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch2_portable_lh r:In r closed2 ->portable_precompile r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rootS].
Local Opaque guest_table.

Theorem initialized_batch2_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed2 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & _ & _ & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW1 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(act_store isW1 wreq1 spT _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch)
(c2_HG r scratchStart en Batch (proj1 Map)Room)(okH2 _ _)(sok2 _)(c2_fall r Batch)).
- exact(closed2_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isW1 (Qz1212.bodyof r)en (rootS r)
signature_helper_lh b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed2_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ apply bool_decide_spec in Div;subst f.
apply(invocation_cell_from_stores s _ actual bd als art a Cs Enter).
split.
* intros de dv u dst v AtWrite Address Value.
destruct(ev_offset de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qz1212.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(precompile_observed_store_lh caller u r args _ ls rt de dv offset dst v ev a
Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply misses_below.
pose proof(closed2_divmnu_stores r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter
AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
* intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(excluded_body _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(excluded_reach _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))
_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+ apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "keccak256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(Own:holds(word_points_to a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(word_points_to a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(initialized_signature_keccak_keeps_assertion input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run
(word_points_to a(memory s a))Fits Own).
Qed.
End Qz1975.

Module Qz1976.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz122d Qz1212 Qz1211 Qz1024 Qz1249 Qz1210 Qz120d ShaEffect RmdEffect Qzaf9 Qzafc Qz1244 Qze89 Qz123e Qz1239 Qz1233 Qz123f Qz1241 Qz1232 Qzde Qze7a Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qz18 Qz4f Qz159 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1962 Qz1973 Qz1974 Qz1975.
Local Definition omitted3_lh := map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:
forallb(fun f=>standard_precompile_helper f || memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.

Local Example batch3_omits_lh:
forallb(fun r=>forallb(fun f=>checked_activation_arguments isW3
(Qz1212.bodyof r)(rootS3 r) f (fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [rootS3].
Local Opaque guest_table.

Local Lemma batch3_helper_cases_lh f:isW3 f=true ->
standard_precompile_helper f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply memb_in in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply memb_in;exact Other.
- apply memb_in in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->portable_precompile r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_batch3_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed3 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller r args
(Qz1212.bodyof r)ls rt Decls Visit Name Here Entry)
as(Map & Room & Sha & Rmd & Heap).
assert(Code:code caller=guest_table)by exact(proj1 Map).
refine(portable_precompile_observed_cell_lh isW3 caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(act_store isW3 wreq3 spT3 _ statT scratchStart (Qz1212.bodyof r)en [] []
(proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch)
(c3_HG r scratchStart en Batch (proj1 Map)Room)(okH3 _ _)(sok3 _)
(c3_fall r Batch)b be de dv s dst v At Raw Address Value).
- exact(closed3_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(closed3_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(rs & Need & Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;
subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(standard_helper_observed_cell_lh s f actual bd als art ev a rs
Cs Standard Enter Current Record Above Outside Need Fits).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "sha256") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(proj2(closed3_sha256_effect r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+ subst f;intros o t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "ripemd160") actual bd als art o Cs
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
exact(closed3_ripemd160_effect r scratchStart en Batch (proj1 Map)scratch_word_lh
(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+ exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(activation_arguments_sound isW3 (Qz1212.bodyof r)en
(rootS3 r) f (fun _=>false)b be p s actual (proj1 Map)
(proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qz1976.

Module Qz1977.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1961 Qz1212 Qz122d Qz1211 Qz1024 Qz1221 Qz1969 Qz1210 Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz18 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz196a Qz1973 Qz1974 Qz1975 Qz1976.
Local Definition pairing_helper_lh f:=standard_precompile_helper f ||
bool_decide(f=strlit "bn254_init") || bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:
forallb(fun r=>checked_activation_calls isWB
(Qz1212.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma batch5_portable_lh r:In r closed5 ->portable_precompile r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque [nSB].
Local Opaque guest_table.

Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F) f args body ls rt rewrite_arg:
Qz81.entry_call s f args body ls rt ->
(forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->
Qz81.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs & Args & Lookup & Tick) Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in *.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as <-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.

Definition inverse_summary_lh {F}(s:state 64 F) args body ls rt a:Prop:=
code s=guest_table -> Qz81.entry_call s(strlit "fq12_inv")args body ls rt ->
(exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\
w2n addr+384<=scratchStart) ->
invocation_cell_post a s body ls.

Theorem initialized_batch5_whole_frame_observed_lh input ctxt initial k site caller r args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
In r closed5 ->calls_here site r args ->
Qz81.entry_call caller r args(Qz1212.bodyof r)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall p s actual body als art,reached(Qz1212.bodyof r)en p s ->
calls_here p(strlit "fq12_inv")actual ->inverse_summary_lh s actual body als art a) ->
invocation_cell_post a caller(Qz1212.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:portable_precompile_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Name. }
destruct(initialized_batch5_layout input ctxt initial k site caller r args ls rt
Decls Visit Batch Here Entry)as(Map & Heap & Statics).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Room:forall p s,reached(Qz1212.bodyof r)en p s ->okG scratchStart statB s)
by(intros p s At;exact(proj2(Statics p s At))).
refine(portable_precompile_observed_cell_lh isWB caller r args _ ls rt ev a Code Name Entry Active
Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts (fun g=>memb g nSB) statB scratchStart
(Qz1212.bodyof r)en [] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap
(b5_root r Batch)Room(okH5 _ _)(sok5 _)(b5_fall)).
- exact(closed5_byte r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWB _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ _ (proj1 Map) _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWB (Qz1212.bodyof r)en nSB
pairing_helper_lh b be p s f actual (proj1 Map)
(proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+ pose proof(portable_precompile_keeps_active caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)
as Current.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s f actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->
bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary (strlit "bn254_init") ltac:(cbn[map In];auto)),
(Ordinary (strlit "fq12_inv") ltac:(cbn[map In];auto)),
(Ordinary (strlit "sha256") ltac:(cbn[map In];auto)),
(Ordinary (strlit "ripemd160") ltac:(cbn[map In];auto))in Need.
exact(standard_helper_observed_cell_lh s f _ bd als art ev a rs Cs Standard
(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current
Record Above Outside Need Fits).
+ apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(initialized_bn_warm_call input ctxt initial k site caller p s
actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+ apply bool_decide_spec in Invert;subst f.
destruct(closed5_wcall r scratchStart en Batch (proj1 Map)scratch_word_lh(N.le_refl _)Heap Room
b be p s(strlit "fq12_inv")actual At Called Summary)as(ie & rs & _ & Need & Fits & Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as <-.
refine(Inverse p s [dst;src] bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP guest_table(strlit "fq12_inv")=
Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(checked_scalar_call_argument s(strlit "fq12_inv")[dst;src]bd als art
_ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)
as(addr & _ & Address & _).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qz1977.

Module Qz1978.
Import Qz1240.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1230 Qz122e Qz1212 Qz122d Qz1024 Qz1225 LinRel Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz123b Qz123e Qze89 Qz4f2 Qz1249 Qz623 Qzbcd Qz81 Qz31e Qze1 Qz5 Qz3 Qz1e Qz18 Qzfcf SiteEm Qz1210 Qz1 Qz120d.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz124a Qz1973 Qz1974 Qz1975 Qz1976 Qz1977.
Local Definition modular_helpers_lh f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked_lh:
checked_activation_calls isWR (Qz1212.bodyof mR)rS modular_helpers_lh=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable_lh:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word_lh:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl_lh:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl_lh:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl_lh:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet_lh:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl_lh:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth_lh {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room_lh {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth_lh _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length_lh {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length_lh {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length_lh {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz81.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length_lh _ _ _ Args).
exact(entered_values_length_lh s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl_lh))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room_lh s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word_lh;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl_lh))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl_lh eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl_lh eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room_lh s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word_lh;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame_lh {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length_lh s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl_lh))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl_lh eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl_lh eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl_lh eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl_lh eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room_lh s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet_lh Enter Run Flow)as(ret & ->).
pose proof scratch_word_lh as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room_lh (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame_lh {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
Qz81.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room_lh vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_observed_lh input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz81.entry_call caller mR args(Qz1212.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
@modular_division_memory_frame_lh HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz1212.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable_lh Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word_lh;lia).
refine(portable_precompile_observed_cell_lh isWR caller mR args _ ls rt ev a Code modular_portable_lh Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz1212.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz1212.bodyof mR)en rS
modular_helpers_lh b be p s f actual Code modular_helpers_checked_lh At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers_lh in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable_lh Entry Active
_ _ AtSite)as Current.
exact(standard_helper_observed_cell_lh s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame_lh s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length_lh s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl_lh))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz1978.

Module Qz1979.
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
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz2ac Qz40 Qz363 Qz1c Qz100f Qz101e Qz42 Qzc9 Qz13 Qzfd0.
Import Qz1226 Qz1218 Qz1227 Qz1228 Qz81.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
(* bn_divmnu entered with the summarized pre_modexp contract keeps every cell at or above H:
   the lexical store bounds of DivmnuLex, with word rooms conditional as in modexp_division_room. *)
Lemma division_decl_frame:FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma division_lookup(q r u m v n un vn:panSem.v 64) body ls rt:
lookup_code guest_table(strlit "bn_divmnu")[q;r;u;m;v;n;un;vn]=Some(body,(ls,rt)) ->
body=bn_division_body /\
ls=(FEMPTY |+ (strlit "q",q) |+ (strlit "r",r) |+ (strlit "u",u) |+ (strlit "m",m) |+ (strlit "v",v) |+ (strlit "n",n) |+ (strlit "un",un) |+ (strlit "vn",vn)).
Proof. unfold lookup_code;rewrite division_decl_frame;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
(* DivmnuLex.bn_division_bounds with the pointer rooms conditional on the entry locals being words. *)
Theorem bn_division_bounds_rooms {F}(en:state 64 F)(H:N) q r m n un vn:code en=guest_table ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
bn_division_store_bounds en H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck & Na & No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach bn_division_body en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H /\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold dv_noalloc in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach bn_division_body en p s0 ->okG H [] s0) by(intros p s0 _ g c p0[]).
assert(OR:okR H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-.
+ rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);exists(8*Z.of_N(w2n m))%Z;split;[exact(leval_scale en 8(lx vm)_(leval_lx en vm m Lm))|lia].
+ rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
+ rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(leval_add en(lconst 8)(lscale 8(lx vm))_ _(leval_const en 8)(leval_scale en 8(lx vm)_(leval_lx en vm m Lm)))|lia].
+ rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+ exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(leval_sub en(lx vn')(lx vm)_ _(leval_lx en vn' n Ln)(leval_lx en vm m Lm))|lia].
+ exists(1-Z.of_N(w2n n))%Z;split;[exact(leval_sub en(lconst 1)(lx vn')_ _(leval_const en 1)(leval_lx en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(chkL_sound(fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H bn_division_body en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] [] dv_lr [] dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se & env & lr & ix & ie & A & O & ORs & Oi & Is & So).
assert(K:ev_offset de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[dv_nooff]in X;destruct(ev_offset de);[discriminate X|reflexivity]. }
exact(storeL_site(fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
(* The reached call bridge: a bn_divmnu activation entered with the pre_modexp contract at bound H leaves every
   cell a with H<=a unchanged, whatever the callee's result. *)
Theorem divmnu_entry_frame {F} a(s:state 64 F) args body ls rt q r u m v n un vn(H:N):
code s=guest_table ->H<=w2n a ->Qz81.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) ->(forall p,r=ValWord p ->w2n p+8*w2n n<=H) ->
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) ->(forall p,vn=ValWord p ->w2n p+8*w2n n<=H) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs & Args & Look & _)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as <-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s)) in Run.
assert(Ce:code en=guest_table) by exact Code.
assert(Bd:bn_division_store_bounds en(w2n a)).
{ apply(bn_division_bounds_rooms en(w2n a)q r m n un vn Ce(w2n_lt a));try reflexivity;try assumption;
intros p E;[pose proof(Bq p E)|pose proof(Br p E)|pose proof(Bun p E)|pose proof(Bvn p E)];lia. }
exact(bn_division_keeps_separated_cell en t a res Ce Bd Run).
Qed.
End Qz1979.

Module Qz197a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz124a Qz1979 Qz1230 Qz122e Qz1212 Qz122d Qz1024 Qz1225 LinRel Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz123b Qz123e Qze89 Qz4f2 Qz1249 Qz623 Qzbcd Qz81 Qz31e Qze1 Qz5 Qz3 Qz1e Qz18 Qzfcf SiteEm Qz1210 Qz1 Qz120d.

Open Scope N_scope.

(* The reached bn_divmnu call bridge: under the summarized pre_modexp contract at scratchStart, the division
   activation keeps every cell at or above scratchStart (DivmnuEntryFrame.divmnu_entry_frame). *)
Theorem modexp_division_frame {F}(a:word 64):scratchStart<=w2n a ->@modular_division_memory_frame F a.
Proof.
intros Above s args vs body ls rt Code Entry Ops Room.
destruct Room as(q & r & u & m & v & n & un & vn & -> & Nm & N1 & M4 & Bq & Br & Bun & Bvn).
intros res t Run _.
exact(divmnu_entry_frame a s args body ls rt q r u m v n un vn scratchStart Code Above Entry Ops
Nm N1 M4 Bq Br Bun Bvn res t Run).
Qed.

(* initialized_modexp_batch7_frame with its division hypothesis discharged. *)
End Qz197a.

Module Qz197b.
Import Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz3e4 Qz17c Qzde Qz1e Qz81 Qz31e Qze1 Qz5 Qz3 Qze3 Qz1024 Qz1218 Qz378 Qz473 Qzfcf SiteEm.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1971 Qz1973 Qz1974 Qz1975 Qz1976 Qz1977 Qz1978.
Local Definition dispatch_cases_lh:=closed++closed2++closed3++[b2R]++
closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked_lh:
forallb(fun f=>memb f dispatch_cases_lh)portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma portable_cases_lh f:portable_precompile f=true ->
In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold portable_precompile;rewrite existsb_exists;intros(g & In & Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(memb_in _ _ (proj1(forallb_forall _ _)portable_cases_checked_lh f In))as Cases.
unfold dispatch_cases_lh in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.

Local Example dispatch_keeps_ev_lh:leaves_active(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma declared_code_lh input ctxt initial k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
code(set_clock k initial)=guest_table.
Proof. intro D;change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque guest_table.

Theorem initialized_dispatch_keeps_observed_cell_lh input ctxt initial k site caller args ls rt ev a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz81.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_observed_cell_lh ev a ->
let en:=set_locals ls(dec_clock caller)in
@modular_division_memory_frame_lh HostMemory.HostMemory a ->
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code_lh input ctxt initial k Decls)as C0.
pose proof(path_code _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached Qz1e.entry_call(set_clock k initial)precompile_dispatch en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Code Entry dispatch_keeps_ev_lh)
as Preserve.
pose proof(dispatch_keeps_assertion en t r (word_points_to a(memory caller a)) Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached Qz1e.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) precompile_dispatch en
p s Code Preserve At));exact Active. }
pose proof(path_code precompile_dispatch en Code p s At)as Cs.
pose proof(Qz1218.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases_lh f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(initialized_batch1_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B1 Called Enter Current Record Above Outside).
- exact(initialized_batch2_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B2 Called Enter Current Record Above Outside).
- exact(initialized_batch3_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(initialized_batch4_whole_frame_observed_lh input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside).
- refine(initialized_batch5_whole_frame_observed_lh input ctxt initial k p s f actual als art ev a
Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached Qz1e.entry_call (set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(initialized_inverse_invocation_frame input ctxt initial k q u inverse_args inv ils irt a Decls
InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(initialized_modexp_batch7_frame_observed_lh input ctxt initial k p s actual als art ev a
Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.




Import Qz197a Qz4a.
(* run_precompile keeps the frame's log and deletion handles ev+88 and ev+136. *)
Theorem initialized_dispatch_keeps_handles input ctxt initial k site caller args ls rt ev off r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site(strlit "run_precompile")args ->
Qz81.entry_call caller(strlit "run_precompile")args precompile_dispatch ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->(off=88 \/off=136) ->
let en:=set_locals ls(dec_clock caller)in
evaluate(precompile_dispatch,en)=(r,t) ->finish_or_error r ->
memory t(ev+n2w off)%w=memory caller(ev+n2w off)%w.
Proof.
intros D Visit Here Entry Active Record Off en Run Flow.
assert(Above:scratchStart<=w2n(ev+n2w off)%w).
{ pose proof Record as(Lo & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite frame_slot_offset by(destruct Off as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Wide:off=88 \/off=136 \/off=112)by tauto.
exact(initialized_dispatch_keeps_observed_cell_lh input ctxt initial k site caller args ls rt ev _ r t D Visit Here Entry Active Record Above
(or_intror(ex_intro _ off(conj Wide eq_refl))) (modexp_division_frame _ Above) Run Flow).
Qed.
End Qz197b.

Module Qz197c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz4a Qz1022 Qzc14 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

(* Reflect the full width of every frame-relative store, excluding the buffer fields at offsets 24, 32 and 40. *)
Fixpoint ev_stores_avoid_buffers (se:senv)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>ev_stores_avoid_buffers se a && ev_stores_avoid_buffers se b
|While _ b=>ev_stores_avoid_buffers se b
|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_buffers((key,sh)::se)b
|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_buffers(srem key se)b
|Store dst value=>match ev_offset dst with
|None=>true
|Some offset=>match vsize se value with
|Some count=>(w2n offset+8*count<=?8) ||
((48<=?w2n offset) && (w2n offset+8*count<=?168)) ||
((184<=?w2n offset) && (w2n offset+8*count<=?232)) ||
((240<=?w2n offset) && (w2n offset+8*count<=?280))
|None=>false
end
end
|_=>true
end.

Local Lemma ev_stores_avoid_buffers_step {F} p(s:state 64 F) q u se:
ev_stores_avoid_buffers se p=true ->sok se s ->lchild p s q u ->
exists se',ev_stores_avoid_buffers se' q=true /\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_buffers]in Check.
- exists((x,sh)::se);split;[exact Check|exact(sok_cons _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(run_keeps_shapes(p,s)None u H (or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(run_keeps_shapes(p,dec_clock s)r u H2
ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(sok_rem se s _ key Shape);intros x Apart.
rewrite set_var_key by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(sok_cons se(set_locals(locals s)u)key sh val Shape H1).
Qed.

Local Lemma ev_stores_avoid_buffers_at {F} root(start s:state 64 F) se p:
ev_stores_avoid_buffers se root=true ->sok se start ->lreach root start p s ->
exists se',ev_stores_avoid_buffers se' p=true /\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path [se' [Ok Exact]] Edge];[exists se;auto|].
exact(ev_stores_avoid_buffers_step a u b t se' Ok Exact Edge).
Qed.

Theorem lexical_ev_store_avoids_buffers {F} root(start s:state 64 F) se dst value offset v:
ev_stores_avoid_buffers se root=true ->sok se start ->
lreach root start (Store dst value) s ->
ev_offset dst=Some offset ->eval s value=Some v ->
w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(ev_stores_avoid_buffers_at root start s se _ Check Shape At)as(se' & Test & Exact).
cbn[ev_stores_avoid_buffers]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(vsize_sound se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test; tauto.
Qed.
Local Example precompile_buffer_table:
forallb(fun item=>negb(precompile_reachable(fst item)) ||
ev_stores_avoid_buffers(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.
Local Strategy opaque [precompile_reachable].
Local Lemma entered_buffer_check {F}(s:state 64 F) f args body ls rt:
code s=guest_table ->precompile_reachable f=true ->
Qz81.entry_call s f args body ls rt ->ev_stores_avoid_buffers(params f)body=true.
Proof.
intros Code Reach(vs & Args & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP guest_table f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_buffer_table _
(Qze79.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked.
unfold params;rewrite D;exact Checked.
Qed.

Import Qz1239 Qzfc0.
Theorem precompile_buffer_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev off:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->(off=24 \/ off=32 \/ off=40) ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words (ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Visit Record Outside Offset Address Value.
pose proof(portable_precompile_keeps_active caller f args body ls rt ev Code Name Entry Active _ _ Visit)
as At.
rewrite(ev_offset_eval u e offset ev dst Offset At Address).
assert (Safe : w2n offset+8*LENGTH(flatten v)<=8 \/
(48<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=168) \/
(184<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=232) \/
(240<=w2n offset /\ w2n offset+8*LENGTH(flatten v)<=280)).
{
destruct(activation_split body(set_locals ls(dec_clock caller))_ _ Visit)
as[Within|(p & s & g & actual & b & als & art & Site & Here & Call & Within)].
- exact(lexical_ev_store_avoids_buffers body(set_locals ls(dec_clock caller))u(params f)e value offset v
(entered_buffer_check caller f args body ls rt Code(portable_precompile_reachable f Name)Entry)
(entry_sok caller f args body ls rt Code Entry)Within Offset Value).
- assert(Cs:code s=guest_table).
{ exact(path_code body(set_locals ls(dec_clock caller))Code p s Site). }
pose proof(portable_precompile_callees caller f args body ls rt Code Name Entry p s g actual Site Here)
as Reach.
exact(lexical_ev_store_avoids_buffers b(set_locals als(dec_clock s))u(params g)e value offset v
(entered_buffer_check s g actual b als art Cs Reach Call)
(entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof (proj1 (proj2 Record)) as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply outside_misses; rewrite !frame_slot_offset by
(change (dimword 64) with 18446744073709551616; lia).
- change (dimword 64) with 18446744073709551616; lia.
- lia.
Qed.
End Qz197c.

Module Qz197d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1231 Qz1233 Qz1210 Qz3e4 Qz17c Qzde Qze7a Qze78 Qz81 Qze1 Qz5 Qz3 Qz1024 Qz1238 Qz1010 Qz17a Qze79 Qze7d Qz1232 Qz17b Qz31e.

Open Scope N_scope.

Import Qz197c Qz1239 Qz4a.
(* Track the buffer base, length and capacity through precompile calls. *)
Definition precompile_buffered_cell (ev a:word 64) :=
(w2n a < w2n ev \/ w2n ev+280 <= w2n a) \/
(exists off, (off=24 \/ off=32 \/ off=40) /\ a=(ev+n2w off)%w).

Theorem precompile_buffered_store {F}
(caller u:state 64 F) f args body ls rt e value offset dst v ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
reached body(set_locals ls(dec_clock caller))(Store e value)u ->
frame_record ev ->precompile_buffered_cell ev a ->
ev_offset e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->
misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr [Away|(i & Off & ->)] Offset Address Value.
- exact (portable_precompile_ev_store caller u f args body ls rt e value offset dst v ev a
C Family Entry Active Reach Fr Away Offset Address Value).
- exact (precompile_buffer_store caller u f args body ls rt e value offset dst v ev i
C Family Entry Active Reach Fr Off Offset Address Value).
Qed.

Theorem portable_precompile_buffered_cell {F}
summary (caller:state 64 F) f args body ls rt ev a:
code caller=guest_table ->portable_precompile f=true ->
Qz81.entry_call caller f args body ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
let en:=set_locals ls(dec_clock caller)in
(forall b entry dst value s ptr v,act summary body en b entry (Store dst value) s ->
ev_offset dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->
w2n ptr+8*LENGTH(flatten v)<=scratchStart) ->
(forall b entry dst value s ptr,act summary body en b entry (StoreByte dst value) s ->
eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) ->
(forall b entry site s g actual pc ls0 sh0,
act summary body en b entry site s ->calls_here site g actual ->summary g=true ->
Qz81.entry_call s g actual pc ls0 sh0 ->invocation_cell_post a s pc ls0) ->
invocation_cell_post a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(activation_keeps_cell summary body en a Code
(checked_callee _ _ _ _ _ _ Code Entry)
(portable_precompile_handlers caller f args body ls rt Code Name Entry)
_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+ intros dst v Address Value.
destruct(ev_offset e)as[offset|]eqn:Place.
* exact(precompile_buffered_store caller s f args body ls rt e e0 offset dst v ev a
Code Name Entry Active (act_reached _ _ _ _ _ _ _ At) Record Outside Place Address Value).
* apply misses_below.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+ intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qz1232 Qz123b Qz1211 Qz123c Qz123d Qz123e Qze89 Qz2ec Qzde Qz17b Qz17a Qzfcf SiteEm Qz81 Qz5 Qz3.

Import Qz123f.
Local Example buffer_read_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Theorem standard_helper_buffered_cell {F}(s:state 64 F) f args body ls rt ev a rs:
code s=guest_table ->standard_precompile_helper f=true ->
Qz81.entry_call s f args body ls rt ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
wreq1 f args=Some rs ->
(forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->
invocation_cell_post a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as [Beyond|(off & Handle & ->)].
{ exact (standard_precompile_helper_frame s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set (a := (ev+n2w off)%w) in *.
unfold standard_precompile_helper in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(heap_helper_keeps_cell s t f args body ls rt r Code Heap Entry Run a).
- apply(invocation_cell_from_stores s f args body ls rt a Code Entry).
exact(checked_scalar_writer_stores s f args body ls rt scratchStart rs
(memb_in _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply memb_in in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memzero_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ apply(invocation_cell_from_stores s _ args body ls rt a Code Entry).
exact(checked_memcpy_stores s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+ intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") args body ls rt r Code
buffer_read_quiet Entry Run Flow)as(ret & ->).
exact(proj2(checked_buffer_read_effect s t args body ls rt ret scratchStart rs
Code Entry Need Fits scratch_narrow Run)a Above).
+ intros r t Run Flow.
refine(charge_gas_keeps_cell s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !frame_address in Eq
by (destruct Record as(_ & Room & _);unfold scratchEnd in Room;
change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz197d.

Module Qz197e.
Import Qz197d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1230 Qz122e Qz1212 Qz122d Qz1024 Qz1225 LinRel Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz123b Qz123e Qze89 Qz4f2 Qz1249 Qz623 Qzbcd Qz81 Qz31e Qze1 Qz5 Qz3 Qz1e Qz18 Qzfcf SiteEm Qz1210 Qz1 Qz120d.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition modular_helpers f:=heap_helper f ||
memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:
checked_activation_calls isWR (Qz1212.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Local Example modular_portable:portable_precompile mR=true.
Proof. vm_compute;reflexivity. Qed.

Local Example scratch_word:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Local Example memcpy_decl:
FLOOKUP guest_table(strlit "memcpy")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:
FLOOKUP guest_table(strlit "memzero")=
Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:
FLOOKUP guest_table(strlit "buffer_read")=
Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:evm_quiet_fn(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:
FLOOKUP guest_table(strlit "bn_divmnu")=
Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"],
(function_body guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [rS].
Local Opaque guest_table.

Local Lemma evaluated_nth {A B}(f:A->option B) xs ys i x y:
extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as <-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as <-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.

Local Lemma relative_argument_room {F}(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
prel_holds scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.

Local Lemma mapped_argument_length {A B}(f:A->option B) xs ys:
extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as <-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as <-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.

Local Lemma entered_values_length {F}(s:state 64 F) f params (vs:list(panSem.v 64)) body ls rt rt0:
code s=guest_table ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length vs=length params.
Proof.
intros Code Lookup(program & Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shape);apply bool_decide_spec in Shape.
symmetry;exact(rel_len _ _ Shape).
Qed.

Local Lemma entered_arguments_length {F}(s:state 64 F) f args body ls rt params rt0:
code s=guest_table ->Qz81.entry_call s f args body ls rt ->
(exists program,FLOOKUP guest_table f=Some(params,(program,rt0))) ->
length args=length params.
Proof.
intros Code(vs & Args & Lookup & Tick) Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.

Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof scratch_word;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_reached_writes (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof scratch_word;lia.
- lia.
Qed.

Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
prel_holds scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
scratchStart<=w2n a ->invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)
as(total & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)
as(off & _ & _ & Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n
Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(quiet_call_finishes_as_return s t (strlit "buffer_read") _ _ ls rt r
Code buffer_quiet Enter Run Flow)as(ret & ->).
pose proof scratch_word as Narrow.
destruct(buffer_read_range (set_locals ls(dec_clock s))t dst n total off ret
Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_ & Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.

Definition modexp_division_room (vs:list(panSem.v 64))(H:N):Prop:=
exists q r u m v n un vn,
vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\
w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\
(forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\
(forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\
(forall p,vn=ValWord p ->w2n p+8*w2n n<=H).

Definition modular_division_memory_frame {F}(a:word 64):Prop:=
forall(s:state 64 F) args vs body ls rt,
code s=guest_table ->
Qz81.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
modexp_division_room vs scratchStart ->
invocation_cell_post a s body ls.

Theorem initialized_modexp_batch7_frame_buffered input ctxt initial k site caller args ls rt ev a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial)site caller ->
calls_here site mR args ->
Qz81.entry_call caller mR args(Qz1212.bodyof mR)ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->scratchStart<=w2n a ->
precompile_buffered_cell ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
invocation_cell_post a caller(Qz1212.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(initialized_precompile_entry_layout input ctxt initial k site caller mR args _ ls rt
Decls Visit modular_portable Here Entry)as(Map & Statics & _ & _ & Alloc).
assert(Code:code caller=guest_table)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof scratch_word;lia).
refine(portable_precompile_buffered_cell isWR caller mR args _ ls rt ev a Code modular_portable Entry Active
Record Above Outside _ _ _).
- exact(actR_store isWR ralts (fun g=>memb g rS) statT retsR prelR prrR rrelR scratchStart
(Qz1212.bodyof mR)en [] [] ([],[]) Code Hd(N.le_refl _)Alloc(proj1 b7_ok)
(b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(b7_fall)
retsR_sound rrelR_sound).
- exact(closed7_byte scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en Code _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz1212.bodyof mR)en rS
modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(closed7_wcall scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run a).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev Code modular_portable Entry Active
_ _ AtSite)as Current.
exact(standard_helper_buffered_cell s (strlit "charge_gas") actual bd als art ev a [] Cs
eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
* exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands
(Relative _(or_introl eq_refl))Above).
* apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(closed7_divmnu scratchStart en Code Hd(N.le_refl _)Alloc Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End Qz197e.

Module Qz197f.
Import Qz1277.
Import Qz31e Qz2ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ba Qz18c0 Qz172e Qz18bd Qz3dc Qz1e Qze1 Qz81 Qz1010 Qz18b6 Qz32a Qz8b3 Qz17c Qze3 Qz123d Qz18 Qz3 Qz5 Qzde.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz18ca Qz6e3 Qz1951 Qz190e Qz4f5 Qz82 Qz55 Qz101f Qz67 Qz54 Qz8f Qz1c6 Qz18d Qzc Qz10 Qz1318 Qz8b1 Qz172e Qz1952 Qz318 Qz3ae Qz3ad Qz319 Qz2db Qz5be Qz1269 Qz7c1 Qz3ab Qz18b5 Qz1953.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.

Import Qz1955 Qz1954 Qz1376 Qz18a0 Qz1370 Qz136c Qz18 Qz136f Qz1369 Qz1279 Qz1956 Qz195e Qz1971 Qz197b Qzd4 Qz6ba Qz4a.
Open Scope N_scope.
Local Opaque evaluate.

(* If a step keeps every owned packet cell, the owned cells themselves are unchanged. *)
Lemma owned_cell_transfer {F}(s t:state 64 F) p r a:
full_packet s p r ->(forall b,owned_packet_cell s p b ->memory t b=memory s b) ->
owned_packet_cell t p a ->owned_packet_cell s p a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) Keep A.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
assert(K136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;apply Keep;left;exists tab;split;[exact P136|right;left;reflexivity]).
assert(Bd:forall b,bounded_deletion_cell s tab b ->memory t b=memory s b)by(intros b B;apply Keep;left;exists tab;split;[exact P136|right;right;exact B]).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite K136,P136 in T';injection T' as <-.
left;exists tab;split;[exact P136|exact(proj1(deletion_cells_transfer s t tab p Room Bd a)D)].
- destruct Own as(l' & data & count & c & L88 & _).
assert(K88:gas_cell t p 88=gas_cell s p 88)by(unfold gas_cell;apply Keep;left;exists tab;split;[exact P136|left;reflexivity]).
rewrite K88,L88 in L;injection L as <-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

(* Owned cells transfer when only the deletion cells (with both handles) are kept. *)
Lemma owned_cell_transfer_dl {F}(s t:state 64 F) p r a:
full_packet s p r ->(forall tab,gas_cell s p 136=panSem.Word tab ->forall b,deletion_log_cells s tab p b ->memory t b=memory s b) ->
owned_packet_cell t p a ->owned_packet_cell s p a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) Keep A.
pose proof Order as(_ & _ & _ & _ & Top).
assert(Room:w2n tab+88<=dimword 64)by(pose proof(w2n_lt p);lia).
specialize(Keep tab P136).
assert(K136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;apply Keep;right;left;reflexivity).
assert(Bd:forall b,bounded_deletion_cell s tab b ->memory t b=memory s b)by(intros b B;apply Keep;right;right;exact B).
destruct A as[(t' & T' & D)|(l & L & i & I & ->)].
- rewrite K136,P136 in T';injection T' as <-.
left;exists tab;split;[exact P136|exact(proj1(deletion_cells_transfer s t tab p Room Bd a)D)].
- destruct Own as(l' & data & count & c & L88 & _).
assert(K88:gas_cell t p 88=gas_cell s p 88)by(unfold gas_cell;apply Keep;left;reflexivity).
rewrite K88,L88 in L;injection L as <-.
right;exists l';split;[exact L88|exists i;split;[exact I|reflexivity]].
Qed.

Import Qz81 Qze3 Qz17c Qz8b3 Qz3dc Qz60d Qz18bd Qz2ac Qze1 Qze89 Qz616 Qz197e Qz1372 Qz8b1 Qz1e Qz197a Qz1218 Qz473 Qz18 Qz4a Qz159 Qz4f.

(* The prologue invariant: full packet, owned cells only from the entry set, operand bank fields kept. *)
Definition prologue_packet_q {F}(p:state 64 F) ev rec (x:state 64 F):=
full_packet x ev rec /\(forall a,owned_packet_cell x ev a ->owned_packet_cell p ev a) /\
memory x(ev+n2w 8)%w=memory p(ev+n2w 8)%w /\memory x(ev+n2w 232)%w=memory p(ev+n2w 232)%w /\
memory x(ev+n2w 88)%w=memory p(ev+n2w 88)%w.

Lemma q_transfer {F}(p x y:state 64 F) ev rec:
memory_globals y=memory_globals x ->mapped x ->mapped y ->prologue_packet_q p ev rec x ->prologue_packet_q p ev rec y.
Proof.
intros E Mx My(Pk & Ow & K8 & K232 & K88).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split;[|split;[|split;[|split]]].
- apply(full_packet_frame x y ev rec Pk(mapped_addrs x y Mx My));[intros low L;unfold allocated_through in *;rewrite Gl;exact L|intros a _;rewrite Mem;reflexivity].
- intros a A;apply Ow;exact(owned_cell_transfer x y ev rec a Pk ltac:(intros b _;rewrite Mem;reflexivity) A).
- rewrite Mem;exact K8.
- rewrite Mem;exact K232.
- rewrite Mem;exact K88.
Qed.

Lemma q_step {F}(p u t:state 64 F) ev rec:
prologue_packet_q p ev rec u ->mapped u ->mapped t ->
(forall low,allocated_through low(globals u) ->allocated_through low(globals t)) ->
(forall a,owned_packet_cell u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->memory t a=memory u a) ->
prologue_packet_q p ev rec t.
Proof.
intros(Pk & Ow & K8 & K232 & K88) Mu Mt Mono Keep.
assert(O88:owned_packet_cell u ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[|split;[|split]]].
- exact(full_packet_frame u t ev rec Pk(mapped_addrs u t Mu Mt)Mono(fun b B=>Keep b(or_introl B))).
- intros a A;apply Ow;exact(owned_cell_transfer u t ev rec a Pk(fun b B=>Keep b(or_introl B))A).
- rewrite(Keep _(or_intror(or_introl eq_refl)));exact K8.
- rewrite(Keep _(or_intror(or_intror eq_refl)));exact K232.
- rewrite(Keep _(or_introl O88));exact K88.
Qed.

Lemma mutates_names f:prologue_mutates f=true ->f=strlit "move_ether" \/f=strlit "run_precompile" \/f=strlit "emit_transfer_log".
Proof.
unfold prologue_mutates,prologue_writers;cbn[existsb];intros H;rewrite !orb_true_iff in H.
destruct H as[H|[H|[H|H]]];try discriminate H;apply bool_decide_spec in H;tauto.
Qed.

Local Example writer_bodies:bodyof(strlit "run_precompile")=precompile_dispatch /\
bodyof(strlit "emit_transfer_log")=function_body guestFn_emit_transfer_log /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.

(* The frame_prologue keeps the active frame's full packet, its owned cells and its operand bank fields. *)
Theorem prologue_keeps_packet input ctxt s0 k p z rr ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start prologue p ->
active_child p ev ->frame_record ev ->full_packet p ev rec ->
(forall a,owned_packet_cell p ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame p a) ->
evaluate(prologue,p)=(rr,z) ->finish_or_error rr ->prologue_packet_q p ev rec z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply(mapped_lift_get _ z(mapped_preserved _ _ _ _ Run Mp)).
apply(prologue_writer_inv p z _ 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E L;exact(mapped_lift_frame _ u t E L).
- intros y E My;apply(q_transfer p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_code _ _ Cp _ _ At)as Cu.
pose proof(mapped_lift_get _ u Mu Pu)as Qu.
set(en:=set_locals ls(dec_clock u))in *.
assert(Child:child_run site u body en).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(mapped_preserved _ _ _ _ Ex Men)as Mt.
apply(q_transfer p t y ev rec E Mt My).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) At))Act)as EvU.
assert(Mono:forall low,allocated_through low(globals u) ->allocated_through low(globals t))
by(intros low L;exact(prologue_writer_heap_floor u t f args body ls rt r low Cu(mutates_names f Wr)Enter L Ex Fl)).
destruct Qu as(Pk & Ow & K8 & K232 & K88).
assert(Sub:forall a,owned_packet_cell u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
destruct(mutates_names f Wr)as[->|[->| ->]].
+ apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+ apply(q_step p u t ev rec(conj Pk(conj Ow(conj K8(conj K232 K88))))Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qz197a.modexp_division_frame HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
* destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
* refine(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
* refine(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+ pose proof(quiet_callee u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(evm_free_sound(_,en)(path_code _ _ (proj1 M) _ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,heap_ptr_at u hp /\w2n hp<=w2n heap_limit)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp & H & Hi).
assert(Pen:full_packet en ev rec)by(apply(full_packet_frame u en ev rec Pk eq_refl);[intros low L;exact L|intros;reflexivity]).
assert(Sen:forall a,owned_packet_cell en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(owned_cell_transfer u en ev rec a Pk ltac:(intros;reflexivity) A)))).
split;[|split;[|split;[|split]]].
* exact(emitter_keeps_packet input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
* intros a A;apply Ow;apply(owned_cell_transfer_dl u t ev rec a Pk);[|exact A].
intros tab T b B;exact(emitter_keeps_dl input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
* rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
* rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
* rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
Qed.
End Qz197f.
