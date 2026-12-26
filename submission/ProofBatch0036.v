From Candidate Require Import ProofBatch0021 ProofBatch0003 ProofBatch0023 ProofBatch0035 ProofBatch0000 ProofBatch0013 ProofBatch0002 ProofBatch0010 ProofBatch0006 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0025 ProofBatch0026 ProofBatch0007 ProofBatch0034 ProofBatch0033 ProofBatch0014 ProofBatch0004 ProofBatch0022 ProofBatch0005 ProofBatch0009 ProofBatch0018 ProofBatch0008 ProofBatch0020 ProofBatch0028 ProofBatch0011 ProofBatch0029 ProofBatch0030 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Logic.Classical_Pred_Type.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.

Module Qz480.
Import Qz2b8 Qz7e Qz2f5 Qz2f6 Qz46d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate.
Fixpoint nonthrowing_loop_code (p:prog 64) : bool :=
match p with
|Seq a b|If _ a b=>nonthrowing_loop_code a && nonthrowing_loop_code b
|Dec _ _ _ b|While _ b=>nonthrowing_loop_code b
|Store _ _|StoreByte _ _=>true
|_=>no_throw_leaf p end.
Lemma nonthrowing_loop_sound {F} (x:prog 64*state 64 F):
nonthrowing_loop_code(fst x)=true ->forall tag err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd].
intros Q tag err t E.
assert(Desc:forall q u,child_run p st q u ->nonthrowing_loop_code q=true ->forall v,evaluate(q,u)<>(Some(Exception tag err),v)).
{ intros q u Step H;exact(IH (q,u) (child_decreases _ _ _ _ Step) H tag err). }
clear IH;destruct p;try solve[exact(no_throw_checked _ Q _ _ _ _ E)|exact(store_no_exception _ _ _ _ _ _ E)|discriminate Q].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [val|] eqn:V;[|discriminate];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as -> _;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) Q _ B).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate.
- apply Bool.andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[res|] u] eqn:L.
+ injection E as -> <-;exact(Desc _ _ (seq_left_run _ _ _) A _ L).
+ exact(Desc _ _ (seq_right_run _ _ _ _ L) B _ E).
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate.
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);[exact(Desc _ _ Step A _ E)|exact(Desc _ _ Step B _ E)].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try discriminate;destruct(negb _) eqn:Z;[|discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by(intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [[res|] u] eqn:R;[destruct res|];try discriminate.
all:try solve[injection E as -> -> <-;exact(Desc _ _ (while_body_run _ _ _ _ G Nz C) Q _ R)].
all:exact(Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto)) Q _ E).
Qed.
Theorem memcpy_never_throws {F} (s t:state 64 F) tag err:
evaluate(function_body guestFn_memcpy,s)<>(Some(Exception tag err),t).
Proof. exact(nonthrowing_loop_sound (function_body guestFn_memcpy,s) eq_refl tag err t). Qed.
End Qz480.

Module Qz481.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition avoids_evm_error {F}(p:prog 64):=forall (s t:state 64 F) x,code s=guest_table ->
evaluate(p,s)<>(Some(Exception(strlit "EvmErr")x),t).
Lemma avoids_seq {F} p q:@avoids_evm_error F p ->@avoids_evm_error F q ->@avoids_evm_error F(Seq p q).
Proof.
intros P Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[injection E as -> ->;exact(P _ _ _ C B)|exact(Q _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
Lemma avoids_dec {F} k sh e p:@avoids_evm_error F p ->@avoids_evm_error F(Dec k sh e p).
Proof. intros P s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(bool_decide _)|];try discriminate E;destruct(evaluate(p,_)) as[r u] eqn:B;injection E as -> _;exact(P (set_var k v s) _ _ C B). Qed.
Lemma avoids_branch {F} g p q:@avoids_evm_error F p ->@avoids_evm_error F q ->@avoids_evm_error F(If g p q).
Proof. intros P Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[exact(P _ _ _ C E)|exact(Q _ _ _ C E)]. Qed.
Lemma avoids_loop {F} g p:@avoids_evm_error F p ->@avoids_evm_error F(While g p).
Proof.
intros P s;remember (clock s) as fuel eqn:Z;revert s Z;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) in E;[|discriminate E].
destruct(clock s=?0) eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:B;[destruct r|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(P (dec_clock s) _ _ C B)].
all:pose proof(evaluate_clock _ _ _ _ B) as Bound;change(clock u<=clock s-1) in Bound;exact(IH (clock u) ltac:(lia) u eq_refl t x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E).
Qed.
End Qz481.

Module Qz482.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481.
Definition callee_avoids {F}(name:mlstring):=forall (args:list(panSem.v 64)) p ls rt,
lookup_code guest_table name args=Some(p,(ls,rt)) ->@avoids_evm_error F p.
Lemma avoids_bound {F} name k sh args tail:@callee_avoids F name ->@avoids_evm_error F tail ->
@avoids_evm_error F (DecCall k sh name args tail).
Proof.
intros Fn P s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E].
destruct(evaluate(tail,_)) as[o u] eqn:R in E;injection E as -> _.
exact(P (set_var k v(set_locals(locals s)z)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) R).
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
Lemma avoids_plain_call {F} name args dst:@callee_avoids F name ->@avoids_evm_error F (panLang.Call(Some(dst,None))name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];destruct dst as[[vk key]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
- injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
Lemma avoids_tail_call {F} name args:@callee_avoids F name ->@avoids_evm_error F (panLang.Call None name args).
Proof.
intros Fn s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
all:try solve[destruct(negb _) in E;discriminate E].
injection E as -> -> _;exact(Fn _ _ _ _ L (set_locals ls(dec_clock s)) _ _ C B).
Qed.
End Qz482.

Module Qz483.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481.
Lemma avoids_foreign_raise {F} tag e:tag<>strlit "EvmErr" ->@avoids_evm_error F(Raise tag e).
Proof. intros N s t v C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP _ _),(eval s e);try discriminate E;destruct(_ && _)%bool in E;congruence. Qed.
Lemma avoids_shared_store {F} op a v:@avoids_evm_error F(ShMemStore op a v).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
unfold sh_mem_store in E;repeat match type of E with context [if ?b then _ else _]=>destruct b;try discriminate E end;
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
Lemma avoids_external_call {F} f a b c d:@avoids_evm_error F(panLang.ExtCall f a b c d).
Proof. intros s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;case_evals E.
repeat match type of E with context[match ?v with Some _=>_|None=>_ end]=>destruct v;try discriminate E end.
destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Qz483.

Module Qz484.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481 Qz482 Qz483.
Fixpoint evm_error_free (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>evm_error_free allow a && evm_error_free allow b
|Dec _ _ _ q|While _ q=>evm_error_free allow q
|panLang.Call None f _|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma evm_error_free_sound {F} allow: (forall f,allow f=true ->@callee_avoids F f) ->
forall p,evm_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env p;induction p;intro B;cbn [evm_error_free] in B.
all:try solve[intros s t err C;exact(nonthrowing_loop_sound (_,s) B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[apply avoids_dec;auto|apply avoids_loop;auto|apply avoids_shared_store|apply avoids_external_call].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_branch;auto].
all:try solve[apply avoids_foreign_raise;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply avoids_plain_call;auto|apply avoids_tail_call;auto].
Qed.
Fixpoint evm_safe_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>evm_error_free(evm_safe_callee k)p|None=>false end end.
Lemma evm_safe_callee_sound {F} fuel name:evm_safe_callee fuel name=true ->@callee_avoids F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [evm_safe_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(evm_error_free_sound _ (fun f=>IH f) b H).
Qed.
End Qz484.

Module Qz485.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481 Qz482 Qz484 Qz2be Qz2bc Qz151 Qz47f Qzdb.
Definition message_set_retdata:=match cleanup_result with Seq p _=>p|_=>panLang.Skip end.
Definition checked_cleanup_helpers:list(prog 64):=[rollback_child_call;child_merge_call;refund_if_charged;incorporate_success_call;message_set_retdata;cleanup_copy;cleanup_release].
Example cleanup_helpers_checked:forallb(evm_error_free(evm_safe_callee 16)) checked_cleanup_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cleanup_helpers_avoid_evm {F} p:List.In p checked_cleanup_helpers ->@avoids_evm_error F p.
Proof. intro In;apply(evm_error_free_sound _ (@evm_safe_callee_sound F 16));exact(proj1(forallb_forall _ _) cleanup_helpers_checked _ In). Qed.
End Qz485.

Module Qz486.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz479 Qzda.

Import Qz2d7 Qz2d8 Qz2d6 Qz2d0.
Import Qz2f1.
Import Qz47e Qz151.
Import Qz47f.
Lemma sequence_normal_parts {F}(p q:prog 64)(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s)) as [[r|] u] eqn:E;[discriminate|eauto].
Qed.
End Qz486.

Module Qz487.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481 Qz482 Qz484 Qz2be Qz2bc Qz151 Qz47f Qzdb.
Import Qz485 Qz486.
Definition returned_message_arm:=Seq incorporate_success_call cleanup_result.
Definition message_result_push (r:prog 64):=match r with Seq _ p=>p|_=>panLang.Skip end.
Example failed_result_shape:failed_message_result=Seq message_set_retdata(message_result_push failed_message_result).
Proof. reflexivity. Qed.
Example returned_result_shape:cleanup_result=Seq message_set_retdata(message_result_push cleanup_result).
Proof. reflexivity. Qed.


Ltac checked_cleanup_statement:=apply cleanup_helpers_avoid_evm;cbv [checked_cleanup_helpers List.In];tauto.
End Qz487.

Module Qz488.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz152.
Import Qz2bc Qz2bd Qz2b7.

Import Qz2be Qz47c Qz7e.
Import Qz47d Qz1a3.
Import Qz47f Qz131.

Import Qz487.
Definition create_dispatch_guard:=Cmp Equal(Var Local(strlit "kind"))(Const(n2w 2)):exp 64.
Definition create_dispatch:=match dispatch_before_release with If _ yes _=>yes|_=>panLang.Skip end.
Definition create_choice:=match create_dispatch with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition successful_create_result:=match create_choice with If _ _ no=>no|_=>panLang.Skip end.
Example create_choice_shape:create_dispatch=Dec(strlit "empty")One (Var Global(strlit "evm_empty"))create_choice /\
create_choice=If(Cmp NotEqual(child_gas_load 160)(Const(n2w 0))) failed_message_arm successful_create_result.
Proof. split;reflexivity. Qed.
End Qz488.

Module Qz489.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz7f Qz5 Qz3 Qz7e Qz19d ProtectedGlobal Qz2b7 Qza5 Qz2be Qz2a5 Qz2b8.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Import Qz2bf.
Fixpoint bound_frame_writes (allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>slot_write offsets a e
| Seq a b|If _ a b=>bound_frame_writes allow offsets a && bound_frame_writes allow offsets b
| Dec _ _ _ b=>bound_frame_writes allow offsets b
| DecCall _ _ f _ q=>allow f && bound_frame_writes allow offsets q
| Call(Some(None,None)) f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma bound_writes_keep_pointer allow offsets p:bound_frame_writes allow offsets p=true ->
globals_check (strlit "ev") allow p=true.
Proof.
induction p;cbn [bound_frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try (apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- apply Bool.andb_true_iff in Q as [A B];apply Bool.andb_true_iff;split;[exact A|apply IHp,B].
Qed.

Definition bound_slot_calls allow offsets:=forall f (vs:list(panSem.v 64)) b ls rt,
allow f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->bound_frame_writes allow offsets b=true.
Lemma reached_bound_slots {F} root (start:state 64 F) ev allow offsets:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->bound_slot_calls allow offsets ->bound_frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
bound_frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as [P Ev]].
pose proof(path_code _ _ Code _ _ Path) as C.
destruct H;cbn [bound_frame_writes] in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as [A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _ (bound_writes_keep_pointer _ _ _ A) _ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as [[[dst|] [h|]]|];try discriminate P.
destruct H as (vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- apply Bool.andb_true_iff in P as [A _];destruct H as(vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ A L)|exact Ev].
- destruct dst;discriminate P.
- apply Bool.andb_true_iff in P as[A Q];split;[exact Q|].
destruct H as(vs & _ & L & _);rewrite C in L.
exact(eq_trans(G f A vs body ls rt L (set_locals ls(dec_clock s)) u _ C H0) Ev).
Qed.

Theorem bound_slots_separate {F} root (start:state 64 F) ev allow offsets addr:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->bound_slot_calls allow offsets ->bound_frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->table_writes_separate root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(reached_bound_slots _ _ _ _ _ C Ev G Calls Check _ _ R) as [Ok Es].
destruct(checked_slot_word _ _ _ _ _ _ _ Ok Es A V) as (i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(reached_bound_slots _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition bound_slot_routine allow offsets key:=match FLOOKUP guest_table key with
|Some(_, (b,_))=>bound_frame_writes allow offsets b|None=>false end.
Lemma bound_slot_calls_checked names offsets:
forallb (bound_slot_routine (member_name names) offsets) names=true ->
bound_slot_calls (member_name names) offsets.
Proof.
intros Q f vs b ls rt H L;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
unfold bound_slot_routine in Q;destruct(FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
End Qz489.

Module Qz48a.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.


Import Qzdb Qz152 Qz192 Qz50 Qz3c Qzd7.
Local Opaque guest_table.


Import Qz2d6 Qz2d4.
Lemma add_sat_bound {F} (s t:state 64 F) x y out:
has_word s(strlit "a")x ->has_word s(strlit "b")y ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists tot,out=ValWord tot /\ w2n tot<=w2n x+w2n y.
Proof.
intros X Y Run;destruct(N.lt_ge_cases (w2n x+w2n y)(dimword 64)) as [Fit|Wrap].
- exists (x+y)%w;split;[exact(add_sat_no_overflow s t x y out X Y Fit Run)|apply Qz2d4.word_add_no_gain].
- destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & V & B & _).
cbn [eval extra.OPT_MMAP] in V;rewrite X,Y in V;injection V as <-;rewrite (proj1 WORD_ADD_0) in B.
set(st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert(A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in B.
cbn [evaluate_body eval] in B;rewrite S,A in B;cbn [ValWord word_cmp] in B.

all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end.
all: try rewrite (evaluate_eqn panLang.Skip) in B;try rewrite (evaluate_eqn(panLang.Return _)) in B;cbn [evaluate_body eval] in B;try rewrite S in B.
all: repeat match type of B with context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
all: injection B as <- _;eexists;split;[reflexivity|pose proof(w2n_lt(x+y)%w);pose proof(w2n_lt(n2w 18446744073709551615:word 64));lia].
Qed.
Theorem state_charge_all_words {F} (s t:state 64 F) ev reg bank debt amount ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
(forall i,List.In i [64;72;192] ->memaddrs s (ev+n2w i)%w) ->
state_gas_fields s ev reg bank debt ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
exists reg' bank' debt',state_gas_fields t ev reg' bank' debt' /\
w2n reg'+w2n bank'+w2n amount=w2n reg+w2n bank /\
w2n bank'=w2n bank-w2n amount /\ debt'=(debt+n2w (w2n amount-w2n bank))%w.
Proof.
intros C G A Dom [R [B D]] Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (bv & z & Bank & Body & ->).
change(eval s (frame_slot 72)=Some bv) in Bank;rewrite(frame_slot_read s ev 72 bank G (Dom 72 ltac:(cbn;auto)) B) in Bank;injection Bank as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (rv & u & Reg & Branch & ->).
change(eval s (frame_slot 64)=Some rv) in Reg;rewrite(frame_slot_read s ev 64 reg G (Dom 64 ltac:(cbn;auto)) R) in Reg;injection Reg as <-.
lazymatch type of Branch with evaluate(_,?st)=_=>set(entry:=st) in Branch end.
assert (Args:has_word entry (strlit "sgl") bank /\ has_word entry (strlit "gl") reg /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as (Be & Ge & Ae).
lazymatch type of Branch with evaluate(Seq (If _ ?yes _) _,_)=_=>pose proof(charge_guard yes _ _ _ _ _ _ _ _ Be Ae eq_refl Branch) as Test end.
destruct(N.ltb_spec (w2n bank) (w2n amount)) as [Low|Enough].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Test) as (vs & pc & ls & rt & v & mid & last & V & L & Call & Later & ->).
cbn [extra.OPT_MMAP eval] in V;rewrite Be,Ge in V;injection V as <-.
assert(Fn:FLOOKUP guest_table (strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code entry) with (code s) in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (callee:=st) in Call end.
destruct(add_sat_bound callee mid bank reg v eq_refl eq_refl Call) as (tot & -> & Bound).
pose proof(@read_only_observation F _ (fun x=>x) (fun _=>false) ltac:(intros f Fail;discriminate Fail)
(function_body guestFn_add_sat) eq_refl callee mid _ C Call) as Fr.
lazymatch type of Later with evaluate(_,?st)=_=>set(pre:=st) in Later end.
assert (PA:has_word pre (strlit "amount") amount /\ has_word pre (strlit "tot") tot).
{ unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct PA as [Ap T].
lazymatch type of Later with evaluate(Seq (If _ ?yes _) _,_)=_=>pose proof(charge_guard yes _ _ _ _ _ _ _ _ T Ap eq_refl Later) as Guard end.
destruct(N.ltb_spec (w2n tot) (w2n amount)) as [Poor|Can].
{ exfalso;rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (Raise _ _)) in Guard;
cbn [evaluate_body eval] in Guard;destruct(FLOOKUP (eshapes pre) (strlit "EvmErr")) in Guard;[destruct(_ && _)%bool in Guard|];discriminate Guard. }
destruct(returned_decl _ _ _ _ _ _ _ Guard) as (rem & final & Val & Stores & ->).
assert(Bp:has_word pre (strlit "sgl") bank) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Be).
cbn [eval extra.OPT_MMAP] in Val;rewrite Ap,Bp in Val;injection Val as <-.
lazymatch type of Stores with evaluate(_,?st)=_=>set(w:=st) in Stores end.
assert(Gw:globals w=globals s) by exact(f_equal (@globals 64 F) Fr).
assert(Mw:memory w=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dw:memaddrs w=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Active:FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev)) by (rewrite Gw;exact G).
assert(Rg:has_word w (strlit "gl") reg) by (unfold w,pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Ge).
assert(Rem:has_word w (strlit "rem") (amount-bank)%w) by (unfold w,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Debt:eval w (frame_slot 192)=Some(ValWord debt)) by
(apply(frame_slot_read _ _ _ _ Active);[rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Mw;exact D]).
pose proof(state_spill_stores w final _ _ _ _ _ Active Rg Rem Debt Stores) as Fields.
exists (reg-(amount-bank))%w,(n2w 0),(debt+(amount-bank))%w;split;[exact Fields|].
assert(Diff:w2n(amount-bank)%w=w2n amount-w2n bank) by (rewrite word_sub_w2n by (apply WORD_LS;lia);reflexivity).
split;[rewrite word_sub_w2n by (apply WORD_LS;lia);change (w2n(n2w 0:word 64)) with 0;lia|].
split;[change(0=w2n bank-w2n amount);lia|rewrite <-Diff,n2w_w2n;reflexivity].
- destruct(return_after_store _ _ _ _ _ _ Test) as (v & Save & End).
assert(X:eval entry (Op Sub [Var Local(strlit "sgl");Var Local(strlit "amount")])=Some(ValWord(bank-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Be,Ae;reflexivity).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 72 G) X Save) as (_ & New & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-.
exists reg,(bank-amount)%w,debt;split.
+ change(state_gas_fields v ev reg (bank-amount)%w debt);unfold state_gas_fields,gas_cell.
split;[rewrite Other by frame_offsets;exact R|split;[exact New|rewrite Other by frame_offsets;exact D]].
+ rewrite word_sub_w2n by (apply WORD_LS;lia);replace (w2n amount-w2n bank) with 0 by lia;rewrite(proj1 WORD_ADD_0);repeat split;try reflexivity;lia.
Qed.

Import Qz2d8.
Theorem saturated_charge_credit {F} (s t:state 64 F) ev reg bank spill amount ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
(forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w) ->
state_gas_fields s ev reg bank spill ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
spendable t ev<=spendable s ev.
Proof.
intros C Ev A Dom Fields Run.
destruct(state_charge_all_words s t ev reg bank spill amount ret C Ev A Dom Fields Run) as (r & b & d & (Reg & _ & Debt) & Sum & Bank & ->).
destruct Fields as (R & _ & S);rewrite(measured_fields s ev _ _ R S),(measured_fields t ev _ _ Reg Debt).
pose proof(word_add_no_gain spill (n2w(w2n amount-w2n bank))) as Cap.
rewrite w2n_n2w,N.mod_small in Cap by(pose proof(w2n_lt amount);lia);lia.
Qed.
End Qz48a.

Module Qz48b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 ProtectedGlobal Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz51 Qz2e3 Qz2c2.
Definition state_charge_slots:list N:=[64;72;192].
Definition state_charge_leaves:=[strlit "add_sat"].
Example state_charge_writes_checked:
List.forallb(bound_slot_routine(member_name state_charge_leaves)state_charge_slots)state_charge_leaves=true /\
List.forallb(preserves_key(strlit "ev")4)state_charge_leaves=true /\
bound_frame_writes(member_name state_charge_leaves)state_charge_slots(function_body guestFn_charge_state_gas)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem placed_state_charge {F}(s t:state 64 F) ev rec tail amount ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_state_gas,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M (Ev & Cur & Ch) Geo A Run;pose proof(frame_gas_slot_access s ev M (proj1 Geo)) as Dom.
destruct(gas_cell s ev 64) as[reg] eqn:Reg;destruct(gas_cell s ev 72) as[bank] eqn:Bank;destruct(gas_cell s ev 192) as[spill] eqn:Spill.
pose proof(saturated_charge_credit s t ev reg bank spill amount ret (proj1 M) Ev A Dom (conj Reg(conj Bank Spill)) Run) as Bound.
destruct state_charge_writes_checked as(Calls & Globals & Slots).
assert(Outside:forall addr,(forall i,List.In i state_charge_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Far;pose proof(bound_slots_separate _ s ev _ _ addr (proj1 M) Ev (slot_globals_checked _ _ Globals)(bound_slot_calls_checked _ _ Calls) Slots Far) as Safe.
exact(run_memory_cell _ _ _ (proj1 M) Safe (_,s) (reached_root _ _) eq_refl _ _ Run). }
destruct(placed_basic _ _ _ Geo) as(Room & Head & Older).
assert(Keep:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Outside;intros i [<-|[<-|[<-|[]]]];apply separated_live_slot;try assumption;lia. }
assert(Flag:cell_nat t ev 104=cell_nat s ev 104).
{ unfold cell_nat,gas_cell;rewrite Outside;[reflexivity|intros i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia]. }
assert(Bits:runnable_bit t ev rec=runnable_bit s ev rec).
{ unfold runnable_bit;rewrite Flag;unfold cell_nat,gas_cell;rewrite Keep;[reflexivity|apply Head;cbn;auto]. }
split.
- split;[rewrite(run_keeps_key _ _ (proj1 active_writer_table) (function_body guestFn_charge_state_gas,s) (proj1 M) eq_refl _ _ Run);exact Ev|split].
+ rewrite(run_keeps_key _ _ (proj2 active_writer_table) (function_body guestFn_charge_state_gas,s) (proj1 M) eq_refl _ _ Run);exact Cur.
+ apply(transport_spill_chain s t ev rec _ (outside_live_frame ev) Ch);[intros f [<-|I];[exact Head|exact(proj2(Older _ I))]|exact Keep].
- change(frame_weight t (ev,rec)+chain_weight t tail<=frame_weight s (ev,rec)+chain_weight s tail).
rewrite(total_footprint s t tail _ Older Keep);unfold frame_weight;cbn [fst snd];rewrite Bits;unfold spendable in Bound;lia.
Qed.
End Qz48b.

Module Qz48c.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d Qz2bc.
Import Qz47b.
Import Qz488 Qz47c Qz3c.
Definition failed_create_restore:=discard "state_restore" [Var Local(strlit "csnap")].
Definition creation_select_snapshot:=match creation_finish_prefix with If _ yes _=>yes|_=>panLang.Skip end.
Definition creation_select_error:=match creation_select_snapshot with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition creation_deposit_handler:=match creation_select_error with If _ yes _=>yes|_=>panLang.Skip end.
Example failed_prefix_shape:creation_finish_prefix=If create_dispatch_guard creation_select_snapshot panLang.Skip /\
creation_select_snapshot=Dec(strlit "csnap")One(read_record 96)creation_select_error /\
creation_select_error=If(Cmp Equal(child_gas_load 160)(Const(n2w 0))) creation_deposit_handler failed_create_restore.
Proof. repeat split;reflexivity. Qed.
End Qz48c.

Module Qz48d.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481.
Import Qz482 Qz484 Qz44f Qz48c.
Import Qz51 Qz50 Qz52 Qz2d6 Qz44.
Definition error_preserves_frame {F}(p:prog 64):=forall(s t:state 64 F) exn,
code s=guest_table ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t) ->memory_globals t=memory_globals s.
Lemma readonly_error_frame {F} p:read_only (fun _=>false)p=true ->@error_preserves_frame F p.
Proof. intros Check s t x C E;exact(read_only_sound _ no_reads_sound _ Check s t _ C E). Qed.
Lemma declared_error_frame {F} key sh e p:@error_preserves_frame F p ->@error_preserves_frame F (Dec key sh e p).
Proof.
intros S s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|];[|discriminate E].
destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as[r u] eqn:Body;injection E as -> <-.
exact(S (set_var key v s) u x C Body).
Qed.
Lemma guarded_error_frame {F} g yes q:always_leaves yes=true ->@avoids_evm_error F yes ->@error_preserves_frame F q ->
@error_preserves_frame F (Seq (If g yes panLang.Skip)q).
Proof.
intros Leaves Safe Q s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E.
cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _) eqn:Guard.
- destruct(evaluate(yes,s)) as[[r|]u] eqn:Y;[injection E as -> ->;exact(False_rect _ (Safe _ _ _ C Y))|exact(False_rect _ (always_leaves_sound _ Leaves _ _ Y))].
- rewrite(evaluate_eqn panLang.Skip) in E;exact(Q s t x C E).
Qed.
Lemma bound_readonly_error_frame {F} key sh f es q:
(forall (vs:list(panSem.v 64)) b ls rt,lookup_code guest_table f vs=Some(b,(ls,rt)) ->read_only (fun _=>false)b=true) ->
@error_preserves_frame F q ->@error_preserves_frame F (DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[o u] eqn:Q in E;injection E as -> <-.
pose proof(Safe (set_var key v(set_locals(locals s)z)) u x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Q) as End.
exact(eq_trans End (read_only_sound _ no_reads_sound _ (Pure _ _ _ _ L) (set_locals ls(dec_clock s)) z _ C B)).
- injection E as -> -> <-;exact(read_only_sound _ no_reads_sound _ (Pure _ _ _ _ L) (set_locals ls(dec_clock s)) z _ C B).
Qed.
Theorem state_charge_exception_unchanged {F}:@error_preserves_frame F (function_body guestFn_charge_state_gas).
Proof.
apply declared_error_frame,declared_error_frame,guarded_error_frame;[reflexivity|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 1));reflexivity|].
apply bound_readonly_error_frame.
- intros vs b ls rt L;unfold lookup_code in L.
assert(Fn:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
- apply guarded_error_frame;[reflexivity|apply(evm_error_free_sound _ (@evm_safe_callee_sound F 1));reflexivity|apply readonly_error_frame;reflexivity].
Qed.
End Qz48d.

Module Qz48e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 ProtectedGlobal Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz51 Qz2e3 Qz2c2.
Import Qz48b Qz46d Qz48d Qz47e Qz46e.
Definition gas_fee_name state_fee:=if state_fee:bool then strlit "charge_state_gas" else strlit "charge_gas".
Definition gas_fee_body state_fee:=function_body(if state_fee:bool then guestFn_charge_state_gas else guestFn_charge_gas).
Example gas_fee_lookup state_fee:FLOOKUP guest_table(gas_fee_name state_fee)=Some([(strlit "amount",One)],(gas_fee_body state_fee,One)).
Proof. destruct state_fee;vm_compute;reflexivity. Qed.
Definition paid_regular state_fee (amount:word 64)(normal:bool):N:=if (negb state_fee && normal)%bool then w2n amount else 0.
Theorem gas_fee_call_chain {F}(s t:state 64 F) state_fee arg amount ev rec tail r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->eval s arg=Some(ValWord amount) ->
evaluate(unary_statement(gas_fee_name state_fee)arg,s)=(r,t) ->(r=None \/ exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+paid_regular state_fee amount (match r with None=>true|_=>false end)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place A E End;unfold unary_statement in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite(proj1 M),gas_fee_lookup in E.
destruct(_ && _)%bool in E;[|injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
destruct(clock s=?0) in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|];rewrite fix_clock_evaluate in E.
set(en:=unary_entry s (strlit "amount")amount).
lazymatch type of E with context[evaluate(gas_fee_body _,?st)]=>change st with en in E end.
destruct(same_memory_chain s en ev rec tail eq_refl Ch) as(Ce & We).
assert(Amt:has_word en(strlit "amount")amount) by(unfold en,unary_entry,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate(gas_fee_body state_fee,en)) as[[o|] v] eqn:Call;[destruct o as[| | | |out|tag exn|evt]|];try solve[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad].
- destruct(negb _) in E;[injection E as <- <-;destruct End as[Bad|[x Bad]];discriminate Bad|injection E as <- <-].
assert(Done:current_chain v ev rec tail /\chain_weight v ((ev,rec)::tail)+paid_regular state_fee amount true<=chain_weight en ((ev,rec)::tail)).
{ destruct state_fee.
- destruct(placed_state_charge en v ev rec tail amount out M Ce Place Amt Call) as(Cv & Weight);split;[exact Cv|change (chain_weight v ((ev,rec)::tail)+0<=chain_weight en ((ev,rec)::tail));lia].
- destruct(charge_placed_chain en v ev rec tail amount out M Ce Place Amt Call) as(Cv & Weight);split;[exact Cv|change(chain_weight v ((ev,rec)::tail)+w2n amount<=chain_weight en ((ev,rec)::tail));lia]. }
destruct Done as(Cv & Less);destruct(same_memory_chain v (set_locals(locals s)v) ev rec tail eq_refl Cv) as(Ct & Wt);split;[exact Ct|rewrite Wt,<-We;exact Less].
- injection E as <- <-;destruct End as[Bad|[x B]];[discriminate Bad|injection B as -> ->].
assert(Same:memory_globals v=memory_globals en).
{ destruct state_fee;[exact(state_charge_exception_unchanged en v _ (proj1 M) Call)|exact(charge_exception_unchanged en v _ _ (proj1 M) Call)]. }
destruct(same_memory_chain en (empty_locals v) ev rec tail Same Ce) as(Ct & Wt);split;[exact Ct|destruct state_fee;change(chain_weight (empty_locals v) ((ev,rec)::tail)+0<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qz48e.

Module Qz48f.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Definition root_funding_words(ev rec:word 64):list(word 64):=[(rec+n2w 16)%w;(ev+n2w 64)%w;(ev+n2w 192)%w].
Lemma root_credit_words {F}(s t:state 64 F) ev rec cap:root_credit s ev rec cap ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") ->
(forall a,List.In a(root_funding_words ev rec) ->memory t a=memory s a) ->root_credit t ev rec cap.
Proof.
intros Credit Ge Gc Mem.
destruct Credit as((Ev & Cur & Ch) & Gas).
assert(K:gas_cell s rec 16=panSem.Word(n2w 0)) by(inversion Ch as[ec rc H|ec rc pa pr kind msg fs NZ L Older];subst;[exact H|inversion Older]).
split.
- split;[rewrite Ge;exact Ev|split;[rewrite Gc;exact Cur|]].
apply spill_root;unfold gas_cell;rewrite Mem;[exact K|left;reflexivity].
- unfold spendable,cell_nat,gas_cell;rewrite !Mem;[exact Gas|right;right;left;reflexivity|right;left;reflexivity].
Qed.
Lemma protected_root_credit {F} root(start:state 64 F) site f args ev rec cap:
code start=guest_table ->leaves_active f=true ->
(forall s p ls rt,reached root start site s ->Qz7e.entry_call s f args p ls rt ->
forall a,List.In a(root_funding_words ev rec) ->table_writes_separate p (set_locals ls(dec_clock s)) a) ->
preserves_invocation root start (fun s=>root_credit s ev rec cap) site f args.
Proof.
intros Code Allowed Layout s p ls rt r t At Credit Enter Run End.
pose proof(path_code _ _ Code _ _ At) as Cs;set(en:=set_locals ls(dec_clock s)) in *.
assert(Mem:forall a,List.In a(root_funding_words ev rec) ->memory t a=memory s a).
{ intros a I;exact(run_memory_cell p en a Cs (Layout s p ls rt At Enter a I) (p,en)(reached_root _ _) (checked_callee _ _ _ _ _ _ Cs Enter) r t Run). }
assert(G:forall key,List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(run_keeps_key _ _ Table (p,en) Cs (allowed_callee _ _ Table _ _ _ _ _ _ Cs Enter Allowed) r t Run). }
exact(root_credit_words s t ev rec cap Credit (G _ (proj1 active_writer_table)) (G _ (proj2 active_writer_table)) Mem).
Qed.
End Qz48f.

Module Qz490.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz1a6 Qz46d Qz46e Qz4c Qz48e Qz48f Qz196 Qz2cb.
Import list.
Import Qz46a Qz469 Qz34f Qz4d Qz4c Qz7.
Lemma snapshot_root_credit {F}(s t:state 64 F) ev rec w cap:
root_credit s ev rec cap ->separated_records ev rec [] ->has_word s(strlit "snapshot")w ->
evaluate(snapshot_store,s)=(None,t) ->root_credit t ev rec cap.
Proof.
intros Fund Geo W Run;pose proof(proj1(proj2(proj1 Fund))) as Cur.
destruct(store_keeps_bindings _ _ _ _ Run) as(_ & G).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ rec 24 Cur) (W:eval s (Var Local(strlit "snapshot"))=_) Run) as(_ & _ & AA).
apply(root_credit_words s t ev rec cap Fund);[rewrite G;reflexivity|rewrite G;reflexivity|].
pose proof(proj1(placed_basic _ _ _ Geo)) as Room;pose proof(proj1(proj2 Geo)) as Gap.
intros a [<-|[<-|[<-|[]]]];apply AA;intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_address in Eq by lia;lia.
Qed.
End Qz490.

Module Qz491.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz112 Qze0.
Import Qz12d Qz113 Qz10f Qz115 Qz12c Qz118.
Lemma product_window a b ds last :
List.length a=8%nat -> List.length b=8%nat -> digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
computed_outputs a b=(ds,last) -> List.length ds=7%nat /\ last<base32 /\ digit_sum ds+base32^7*last<2*bn_prime /\
equivalent (montgomery_radix*canonical_reduce(digit_sum ds+base32^7*last)) (digit_sum a*digit_sum b).
Proof.
intros A B Product;unfold computed_outputs;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;intro U.
destruct (lower_trace a b 8 0 [] 0 m c eq_refl ltac:(lia) L) as (ms & -> & Len & Small & T).
destruct (upper_trace a b ms 7 8 c ds last ltac:(lia) U) as [Out High].
assert (Eq:digit_sum a*digit_sum b+digit_sum ms*bn_prime=montgomery_radix*(digit_sum ds+base32^7*last)).
{ apply full_montgomery_balance;try assumption.
change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7);rewrite List.map_app;eapply trace_append;[exact T|exact High]. }
pose proof(digits_below_radix _ Small) as M;rewrite Len in M;change (digit_sum ms<montgomery_radix) in M.
assert (P:2*bn_prime<montgomery_radix) by (vm_compute;reflexivity).
assert (Ubound:digit_sum ds+base32^7*last<2*bn_prime).
{ assert (digit_sum ms*bn_prime<montgomery_radix*bn_prime) by (apply N.mul_lt_mono_pos_r;[vm_compute;reflexivity|exact M]).
nia. }
split;[exact Out|split;[|split;[exact Ubound|]]].
-
change montgomery_radix with (base32^7*base32) in P;assert (0<base32^7) by (vm_compute;reflexivity);nia.
- pose proof(f_equal (fun n=>n mod bn_prime) Eq) as Cong;cbn beta in Cong;rewrite N.Div0.mod_add in Cong.
set(raw:=digit_sum ds+base32^7*last) in *;unfold equivalent,canonical_reduce;destruct(N.ltb_spec raw bn_prime);[symmetry;exact Cong|].
replace(montgomery_radix*raw) with (montgomery_radix*(raw-bn_prime)+montgomery_radix*bn_prime) in Cong by nia;rewrite N.Div0.mod_add in Cong;symmetry;exact Cong.
Qed.
Theorem accumulator_window {F} (s t:state 64 F) a b v :
code s=guest_table -> entry_registers s a b 0 -> List.length a=8%nat -> List.length b=8%nat ->
digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
evaluate(accumulator,s)=(Some(panSem.Return v),t) -> number v (montgomery_product a b).
Proof.
intros C Entry A B Product E;pose proof(lower_execution 8 s 0 a b [] 0 ltac:(lia) eq_refl Entry ltac:(intros i I;lia)) as Low.
unfold montgomery_product;destruct (lower_columns a b 0 8 [] 0) as [m c] eqn:L;destruct Low as (u & Eu & Fu & Rl).
pose proof(upper_execution 7 u 8 a b m [] c ltac:(lia) eq_refl Eu Fu ltac:(intros i I;lia)) as High.
destruct (upper_columns a b m 8 7 c) as [ds last] eqn:U;destruct High as (z & (_ & _ & _ & Carry & _) & Out & Rh).
assert (Code:code z=guest_table) by (rewrite (run_preserves_code _ u z Rh),(run_preserves_code _ s u Rl);exact C).
assert (Calc:computed_outputs a b=(ds,last)) by (unfold computed_outputs;rewrite L;exact U).
destruct (product_window a b ds last A B Product Calc) as (Len & Small & _).
destruct (packed_outputs z ds last Len Small Out Carry) as (raw & V & Num).
rewrite guest_montgomery_columns in E;change (List.seq 0 15) with (List.seq 0 8++List.seq 8 7) in E.
rewrite List.flat_map_app,List.fold_right_app,Rl,Rh in E.
exact (output_reduction_value z t raw _ v Code V Num E).
Qed.
Theorem fq_mul_window {F} (s t:state 64 F) a b c d e f g h v :
let xs:=[a;b;c;d] in let ys:=[e;f;g;h] in code s=guest_table ->
holds_limbs s (strlit "a") xs -> holds_limbs s (strlit "b") ys ->
limbs_value xs*limbs_value ys<montgomery_radix*bn_prime ->
evaluate(function_body guestFn_fq_mul,s)=(Some(panSem.Return v),t) ->
number v (bn_mul (limbs_value xs) (limbs_value ys)).
Proof.
intros xs ys Code A B Product E;rewrite checked_setup_program in E.
set (st:=setup_state xs ys setup_steps s).
assert (Hx:split_digits 8 (limbs_value xs)=limb_parts xs).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small xs)). }
assert (Hy:split_digits 8 (limbs_value ys)=limb_parts ys).
{ rewrite <-limb_parts_value;exact (split_digits_unique _ (limb_parts_small ys)). }
unfold bn_mul;rewrite Hx,Hy.
refine (setup_run setup_steps accumulator s a b c d e f g h
(fun ret=>number ret (montgomery_product (limb_parts xs) (limb_parts ys))) checked_setup A B _ _ _ E).
intros r u Run;destruct r as [res|];[destruct res;try exact Logic.I|exact Logic.I].
eapply (accumulator_window st u (limb_parts xs) (limb_parts ys));[unfold st;rewrite setup_code;exact Code|apply setup_entry|reflexivity|reflexivity|rewrite !limb_parts_value;exact Product|exact Run].
Qed.

Lemma column_product_value a b ds last:computed_outputs a b=(ds,last) ->montgomery_product a b=canonical_reduce(digit_sum ds+base32^7*last).
Proof.
unfold computed_outputs,montgomery_product;destruct(lower_columns a b 0 8 [] 0) as [m c];destruct(upper_columns a b m 8 7 c);intros [= <- <-];reflexivity.
Qed.
Local Opaque computed_outputs montgomery_product.
Lemma digit_product_window a b:List.length a=8%nat ->List.length b=8%nat ->digit_sum a*digit_sum b<montgomery_radix*bn_prime ->
montgomery_product a b<bn_prime /\equivalent (montgomery_radix*montgomery_product a b)(digit_sum a*digit_sum b).
Proof.
intros A B Product;destruct(computed_outputs a b) as [ds last] eqn:E.
destruct(product_window _ _ _ _ A B Product E) as (_ & _ & Bound & Cong).
rewrite(column_product_value _ _ _ _ E);split;[|exact Cong].
set(raw:=digit_sum ds+base32^7*last) in *;unfold canonical_reduce;destruct(N.ltb_spec raw bn_prime);lia.
Qed.
Theorem bn_mul_window a b:a<montgomery_radix ->b<montgomery_radix ->a*b<montgomery_radix*bn_prime ->
bn_mul a b<bn_prime /\equivalent (montgomery_radix*bn_mul a b)(a*b).
Proof.
intros A B Product;unfold bn_mul;pose proof(digit_product_window _ _ (split_count 8 a)(split_count 8 b)) as W.
rewrite(split_value 8 a A),(split_value 8 b B) in W;exact(W Product).
Qed.
Lemma mixed_product_size a b:a<montgomery_radix ->b<montgomery_radix ->(a<bn_prime \/ b<bn_prime) ->
a*b<montgomery_radix*bn_prime.
Proof. intros A B [R|R];[rewrite N.mul_comm|];apply N.mul_lt_mono;assumption. Qed.
Local Opaque bn_mul.
Theorem bn_mul_mixed a b:a<montgomery_radix ->b<montgomery_radix ->(a<bn_prime \/b<bn_prime) ->
bn_mul a b<bn_prime /\equivalent (bn_mul a b)(a*b*inverse_radix).
Proof.
intros A B One;destruct(bn_mul_window a b A B (mixed_product_size a b A B One)) as (Bound & H).
split;[exact Bound|];pose proof(equivalent_times _ _ inverse_radix H) as Scaled.
rewrite <-N.mul_assoc,(N.mul_comm (bn_mul a b) inverse_radix),N.mul_assoc in Scaled.
unfold equivalent in *;rewrite <-Scaled,N.Div0.mul_mod.
change((montgomery_radix*inverse_radix) mod bn_prime) with 1;rewrite N.mul_1_l,N.Div0.mod_mod;reflexivity.
Qed.
End Qz491.

Module Qz492.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz112 Qze0.
Import Qz12d Qz113 Qz10f Qz115 Qz12c Qz118.
Import Qz491 Qz11a Qz12e Qz121.
Local Opaque bn_mul.
Theorem full_leading_product top lead inv :
top<montgomery_radix -> lead<montgomery_radix -> inv<bn_prime -> equivalent (inv*lead) 1 ->
bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead=top mod bn_prime.
Proof.
intros T L I Unit.
assert (S:inverse_scale<bn_prime) by (vm_compute;reflexivity).
pose proof (proj1 (bn_mul_spec _ _ I S)) as IS.
assert(P:bn_prime<montgomery_radix) by(vm_compute;reflexivity).
destruct(bn_mul_mixed top (bn_mul inv inverse_scale) T ltac:(lia) (or_intror IS)) as (QS & Inner).
destruct(bn_mul_mixed _ _ ltac:(exact(N.lt_trans _ _ _ QS P)) L (or_introl QS)) as (Reduced & Outer).
assert (Eq:equivalent (bn_mul (bn_mul top (bn_mul inv inverse_scale)) lead) top).
{ eapply eq_trans;[exact Outer|].
pose proof (equivalent_times _ _ (lead*inverse_radix) Inner) as Q.
replace (bn_mul top (bn_mul inv inverse_scale)*lead*inverse_radix) with (bn_mul top (bn_mul inv inverse_scale)*(lead*inverse_radix)) by ring.
eapply eq_trans;[exact Q|].
pose proof (equivalent_times _ _ (top*inverse_radix*lead*inverse_radix) (bn_mul_reduced _ _ I S)) as C.
replace (top*bn_mul inv inverse_scale*inverse_radix*(lead*inverse_radix)) with
(bn_mul inv inverse_scale*(top*inverse_radix*lead*inverse_radix)) by ring.
eapply eq_trans;[exact C|].
replace (inv*inverse_scale*inverse_radix*(top*inverse_radix*lead*inverse_radix)) with
((inv*lead)*(inverse_scale*inverse_radix^3*top)) by (change (inverse_radix^3) with (inverse_radix*inverse_radix*inverse_radix);ring).
eapply eq_trans;[exact (equivalent_times _ _ _ Unit)|];rewrite N.mul_1_l.
pose proof(equivalent_times (inverse_scale*inverse_radix^3) 1 top ltac:(vm_compute;reflexivity)) as Last.
rewrite N.mul_1_l in Last;exact Last. }
unfold equivalent in Eq;rewrite N.mod_small in Eq at 1 by exact Reduced;exact Eq.
Qed.

Definition leading_remainder top:=top-top mod bn_prime.
Lemma leading_remainder_multiple top:leading_remainder top=(top/bn_prime)*bn_prime.
Proof.
unfold leading_remainder;pose proof(N.div_mod top bn_prime ltac:(vm_compute;discriminate));nia.
Qed.
Lemma leading_remainder_fixed top:leading_remainder(leading_remainder top)=leading_remainder top.
Proof.
unfold leading_remainder at 1;rewrite leading_remainder_multiple,N.Div0.mod_mul,N.sub_0_r;reflexivity.
Qed.
Lemma stalled_multiplier top inverse:top<montgomery_radix ->inverse<bn_prime ->top mod bn_prime=0 ->
bn_mul top inverse=0.
Proof.
intros T I Z;assert(P:bn_prime<montgomery_radix) by(vm_compute;reflexivity).
destruct(bn_mul_mixed top inverse T ltac:(lia) (or_intror I)) as (B & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact B.
rewrite N.Div0.mul_mod in E;rewrite (N.Div0.mul_mod top inverse bn_prime),Z in E;exact E.
Qed.
End Qz492.

Module Qz493.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qz112 Qze0.
Import Qz12d Qz113 Qz10f Qz115 Qz12c Qz118.
Import Qz491 Qz11a Qz12e Qz121.
Local Opaque bn_mul.
Import Qz492 Qz12f Qzde.
Lemma number_radix v n:number v n ->n<montgomery_radix.
Proof. intros(a & b & c & d & _ & <-);exact(limbs_below_modulus [a;b;c;d]). Qed.
Lemma mixed_lookup:FLOOKUP guest_table(strlit "fq_mul")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_mul,quad_shape)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table function_body guestFn_fq_mul.
Lemma multiply_mixed_arguments {F} (s t:state 64 F) q b pc ls sh v av bv:
number av q ->number bv b ->(q<bn_prime \/b<bn_prime) ->code s=guest_table ->
lookup_code(code s)(strlit "fq_mul")[av;bv]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) -> number v(bn_mul q b).
Proof.
intros A B One C L Run;pose proof(mixed_product_size _ _ (number_radix _ _ A)(number_radix _ _ B) One) as Product.
destruct A as (a1 & a2 & a3 & a4 & -> & <-);destruct B as (b1 & b2 & b3 & b4 & -> & <-).
unfold lookup_code in L;rewrite C,mixed_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
eapply(fq_mul_window entry t a1 a2 a3 a4 b1 b2 b3 b4 v C);[reflexivity|reflexivity|exact Product|exact Run].
Qed.
Theorem inverse_leading_residue lead top inverse:fq_inv_result lead inverse ->top<montgomery_radix ->lead<montgomery_radix ->
exists k,number inverse k /\k<bn_prime /\bn_mul(bn_mul top k)lead=top mod bn_prime /\
bn_mul (leading_remainder top) k=0.
Proof.
intros(x & (X & Inv) & Value) T L;exists(bn_mul x inverse_scale);split;[exact Value|].
assert(K:bn_mul x inverse_scale<bn_prime) by(exact(proj1(bn_mul_spec x inverse_scale X ltac:(vm_compute;reflexivity)))).
split;[exact K|split;[apply full_leading_product;try assumption;rewrite N.mul_comm;exact Inv|]].
apply stalled_multiplier;[unfold leading_remainder;lia|exact K|rewrite leading_remainder_multiple;apply N.Div0.mod_mul].
Qed.
End Qz493.

Module Qz494.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz64 Qz137 Qz12a Qz12f Qz133 Qz130 Qz132.
Import Qz138 Qz493 Qz492 Qz491.
Lemma mixed_field_sub {F} (s t:state 64 F) x y v:
code s=guest_table -> local_number s (strlit "a") x -> local_number s (strlit "b") y ->
y<bn_prime -> evaluate(function_body guestFn_fq_sub,s)=(Some(panSem.Return v),t) ->
number v (sub_coefficient x y bn_prime).
Proof.
intros C X Y B Run;destruct(N.ltb_spec x y) as [Less|Ge].
- apply(fq_sub_value s t x y v C X Y ltac:(lia) B Run).
- unfold sub_coefficient;
replace (x <? y) with false by (symmetry;apply N.ltb_ge;exact Ge).
exact(field_sub_ordered s t x y v C X Y Ge Run).
Qed.
Theorem mixed_submul_store {F} (s t:state 64 F) x y base shift i :
code s=guest_table -> local_number s (strlit "ai") x -> local_number s (strlit "p") y -> y<bn_prime ->
has_word s (strlit "a") base -> has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
shift+i<13 -> evaluate(submul_write,s)=(None,t) ->
slot_number t base (shift+i) (sub_coefficient x y bn_prime).
Proof.
intros C (av & A & An) (pv & P & Pn) Yb Base Sh Id Bound E.
destruct (seq_done _ _ _ _ E) as (mid & Sub & Rest).
destruct (seq_done _ _ _ _ Rest) as (z & Store & Inc).
destruct (updated_local _ _ _ _ _ Sub) as (args & p & ls & shape & ret & done_ & Args & Look & R & Loc).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,P in Args;injection Args as <-.
assert (D:FLOOKUP guest_table (strlit "fq_sub")=Some([(strlit "a",quad_shape);(strlit "b",quad_shape)],(function_body guestFn_fq_sub,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of R with evaluate(_,?entry)=_=>assert (Z:number ret (sub_coefficient x y bn_prime)) by
(apply (mixed_field_sub entry done_ x y ret C);[exists av;split;[reflexivity|exact An]|exists pv;split;[reflexivity|exact Pn]|exact Yb|exact R]) end.
assert (V:eval mid (Var Local(strlit "ai"))=Some ret) by (cbn [eval];rewrite Loc,FLOOKUP_UPDATE;reflexivity).
assert (At:eval mid submul_address=Some(ValWord(base+n2w(32*(shift+i)))%w)).
{ apply shifted_slot_addr;unfold has_word;rewrite Loc,FLOOKUP_UPDATE;assumption. }
pose proof (@read_only_sound F _ no_reads_sound submul_increment eq_refl z t _ (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C)) Inc) as End.
apply (slot_memory z t);[exact (f_equal fst End)|exact (stored_slot_number mid z submul_address (Var Local(strlit "ai")) base (shift+i) _ ret Bound At V Z Store)].
Qed.
Theorem mixed_submul_iteration {F} (s t:state 64 F) dst src shift i quotient lead top :
code s=guest_table -> has_word s (strlit "a") dst -> has_word s (strlit "b") src ->
has_word s (strlit "s") (n2w shift) -> has_word s (strlit "i") (n2w i) ->
local_number s (strlit "q") quotient -> slot_number s src i lead -> slot_number s dst (shift+i) top ->
quotient<bn_prime -> shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) ->
slot_number t dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime).
Proof.
intros C A B Sh I (q & Q & Qn) Lead Top Qb Bound Run.
destruct (normal_decl _ _ _ _ _ _ Run) as (bi & u & Read & Bind & ->).
set (sb:=set_var (strlit "bi") bi s) in *.
assert (Bi:number bi lead).
{ eapply (loaded_slot s coeff_addr src i lead bi);[|exact Lead|exact Read].
unfold coeff_addr;rewrite (indexed_eval _ _ _ _ _ 32 B I);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & prod & z & last & Vs & Look & Mul & Decl & ->).
cbn [extra.OPT_MMAP eval sb locals set_var set_locals] in Vs;rewrite !FLOOKUP_UPDATE in Vs;rewrite Q in Vs;injection Vs as <-.
pose proof (multiply_mixed_arguments sb z quotient lead p ls sh prod q bi Qn Bi (or_introl Qb) C Look Mul) as Pr.
assert (Memory:memory z=memory s).
{ assert (Cs:code sb=guest_table) by exact C;rewrite Cs in Look.
exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock sb)) z _ C Mul)). }
set (sp:=set_var (strlit "p") prod (set_locals (locals sb) z)) in *.
destruct (normal_decl _ _ _ _ _ _ Decl) as (ai & fin & Ai & Write & ->).
set (sa:=set_var (strlit "ai") ai sp) in *.
assert (Local: has_word sp (strlit "a") dst /\ has_word sp (strlit "s") (n2w shift) /\ has_word sp (strlit "i") (n2w i)).
{ unfold has_word,sp,sb;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as (Da & Ss & Ii).
assert (Num:number ai top).
{ apply (loaded_slot sp submul_address dst (shift+i) top ai (shifted_slot_addr sp dst shift i Da Ss Ii));[apply (slot_memory s);assumption|exact Ai]. }
change (slot_number fin dst (shift+i) (sub_coefficient top (bn_mul quotient lead) bn_prime)).
apply (mixed_submul_store sa fin top (bn_mul quotient lead) dst shift i);[exact (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)| | |exact (proj1(bn_mul_mixed quotient lead (number_radix _ _ Qn) (number_radix _ _ Bi) (or_introl Qb)))| | | |exact Bound|exact Write].
- exists ai;split;[unfold sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Num].
- exists prod;split;[unfold sa,sp;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Pr].
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Da.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ss.
- unfold has_word,sa;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Ii.
Qed.
End Qz494.

Module Qz495.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz64 Qz137 Qz12a Qz12f Qz133 Qz130 Qz132.
Import Qz138 Qz493 Qz492 Qz491.
Import Qz494 Qzde.
Import Logic.Classical_Pred_Type.
Lemma equal_limb_values (xs ys:list(word 64)):length xs=length ys ->limbs_value xs=limbs_value ys ->xs=ys.
Proof.
revert ys;induction xs as [|a xs IH];intros [|b ys] Size Eq;try discriminate Size;[reflexivity|].
cbn [limbs_value] in Eq.
assert(A:=w2n_lt a);assert(B:=w2n_lt b);change (dimword 64) with 18446744073709551616 in A,B.
assert(W:w2n a=w2n b).
{ pose proof(f_equal(fun n=>n mod 18446744073709551616) Eq) as M;cbn beta in M.
rewrite !(N.mul_comm 18446744073709551616),!N.Div0.mod_add in M;rewrite !N.mod_small in M by assumption;exact M. }
assert(a=b) by (rewrite <-(n2w_w2n a),<-(n2w_w2n b);rewrite W;reflexivity).
f_equal;[assumption|apply IH;[injection Size;auto|lia]].
Qed.
Lemma same_slot_value {F} (s t:state 64 F) base i x:
slot_number s base i x ->slot_number t base i x ->
forall k,k<4 ->coefficient_cell t base i k=coefficient_cell s base i k.
Proof.
intros(a & b & c & d & V & A & B & C & D)(e & f & g & h & U & E & G & H & I).
pose proof(equal_limb_values [a;b;c;d] [e;f;g;h] eq_refl (eq_trans V(eq_sym U))) as L.
injection L as <- <- <- <-;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct Cases as [->|[->|[->| ->]]];congruence.
Qed.
Lemma zero_mixed_product b:b<montgomery_radix -> bn_mul 0 b=0.
Proof.
intro B;assert(Z:0<bn_prime) by(vm_compute;reflexivity).
destruct(bn_mul_mixed 0 b ltac:(vm_compute;reflexivity) B (or_introl Z)) as (Bound & E).
unfold equivalent in E;rewrite N.mod_small in E at 1 by exact Bound;exact E.
Qed.
Theorem zero_submul_memory_step {F} (s t:state 64 F) dst src shift i lead top:
division_args s dst src shift 0 -> has_word s (strlit "i") (n2w i) ->
slot_number s src i lead ->slot_number s dst (shift+i) top ->shift+i<13 ->
evaluate(snd submul_loop,s)=(None,t) -> memory t=memory s.
Proof.
intros (Code & A & B & Sh & Q) I Lead Top Cap Run.
assert(L:lead<montgomery_radix).
{ destruct Lead as (a & b & c & d & <- & _);exact(limbs_below_modulus [a;b;c;d]). }
pose proof(mixed_submul_iteration s t dst src shift i 0 lead top Code A B Sh I Q Lead Top ltac:(vm_compute;reflexivity) Cap Run) as Updated.
rewrite (zero_mixed_product _ L) in Updated;unfold sub_coefficient in Updated.
replace (top <? 0) with false in Updated by (symmetry;apply N.ltb_ge;lia);rewrite N.sub_0_r in Updated.
apply functional_extensionality;intro addr;destruct(classical_dec (outside_slot dst addr (shift+i))) as [Out|Inside].
- exact(submul_iteration_other s t dst shift i Code A Sh I Run addr Out).
- unfold outside_slot in Inside;apply Classical_Pred_Type.not_all_ex_not in Inside;destruct Inside as [k K].
assert(Kb:k<4) by (apply NNPP;intro N;apply K;contradiction).
assert(At:addr=(dst+n2w(32*(shift+i)+8*k))%w) by (apply NNPP;intro N;apply K;auto).
subst addr;exact(same_slot_value s t dst (shift+i) top Top Updated k Kb).
Qed.
End Qz495.

Module Qz496.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz64 Qz137 Qz12a Qz12f Qz133 Qz130 Qz132.
Import Qz138 Qz493 Qz492 Qz491.
Import Qz494 Qzde.
Import Logic.Classical_Pred_Type.
Import Qz495 Qz12e.
Definition leading_value_progress {F} (orig:state 64 F) dst src shift n q lead top i (s:state 64 F) :=
division_args s dst src shift q /\ slot_number s src n lead /\
(if i<=?n then slot_number s dst (shift+n) top else
slot_number s dst (shift+n) (sub_coefficient top (bn_mul q lead) bn_prime)) /\
forall j k,shift+n<j<13 -> k<4 -> coefficient_cell s dst j k=coefficient_cell orig dst j k.
Lemma full_step_progress {F} (orig s t:state 64 F) dst src shift n q lead top i :
shift+n<13 -> array_disjoint dst src -> q<bn_prime ->
i<=n -> has_word s (strlit "i") (n2w i) -> leading_value_progress orig dst src shift n q lead top i s ->
evaluate(snd submul_loop,dec_clock s)=(None,t) -> leading_value_progress orig dst src shift n q lead top (i+1) t.
Proof.
intros Cap Disjoint Q Active I (Args & Src & Top & High) Run.
pose proof (submul_step_args _ _ _ _ _ _ Args Run) as Args'.
destruct Args as (C & A & B & Sh & Qn).
pose proof (submul_iteration_other (dec_clock s) t dst shift i C A Sh I Run) as Frame.
rewrite (proj2 (N.leb_le _ _) Active) in Top.
split;[exact Args'|];split.
- apply (slot_cells_transfer s);[intros k K;apply Frame,Disjoint;lia|exact Src].
- split.
+ destruct (N.leb_spec (i+1) n) as [Earlier|Last].
* apply (slot_cells_transfer s);[intros k K;apply Frame,distinct_slot;lia|exact Top].
* assert (i=n) by lia;subst i;exact(mixed_submul_iteration (dec_clock s) t dst src shift n q lead top C A B Sh I Qn Src Top Q Cap Run).
+ intros j k J K;rewrite <- (High j k J K);apply Frame,distinct_slot;lia.
Qed.
Theorem full_submul_return {F} (s t:state 64 F) dst src shift n q lead top ret :
division_args s dst src shift q -> has_word s (strlit "db") (n2w n) ->
slot_number s src n lead -> slot_number s dst (shift+n) top -> shift+n<13 -> array_disjoint dst src ->
q<bn_prime ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) ->
slot_number t dst (shift+n) (sub_coefficient top (bn_mul q lead) bn_prime) /\
(forall j k,shift+n<j<13 -> k<4 -> coefficient_cell t dst j k=coefficient_cell s dst j k).
Proof.
intros Args D Src Top Cap Disjoint Q E.
set (P:=leading_value_progress s dst src shift n q lead top).
assert (Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ unfold P,leading_value_progress;destruct Args as (C & A & B & Sh & v & V & Val).
split;[unfold division_args,has_word,local_number;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto|].
rewrite (proj2(N.leb_le 0 n)(N.le_0_l n));split;[exact Src|split;[exact Top|intros;reflexivity]]. }
destruct (submul_routine_fold n P s t ret ltac:(lia) D Start
(fun i u v=>full_step_progress s u v dst src shift n q lead top i Cap Disjoint Q) E) as (last & Post & Mem).
destruct Post as (_ & _ & Zero & High);rewrite (proj2(N.leb_gt (n+1) n) ltac:(lia)) in Zero.
split;[exact(slot_memory last t _ _ _ Mem Zero)|unfold coefficient_cell in *;rewrite Mem;exact High].
Qed.
End Qz496.

Module Qz497.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Lemma slot_number_empty {F} (s:state 64 F) base j x:
slot_number s base j x -> (empty_slot s base j <-> x=0).
Proof.
intros(a & b & c & d & V & A & B & C & D);split.
- intro Z;pose proof(Z 0 ltac:(lia)) as Z0;pose proof(Z 1 ltac:(lia)) as Z1;pose proof(Z 2 ltac:(lia)) as Z2;pose proof(Z 3 ltac:(lia)) as Z3.
rewrite A in Z0;rewrite B in Z1;rewrite C in Z2;rewrite D in Z3;injection Z0 as ->;injection Z1 as ->;injection Z2 as ->;injection Z3 as ->;exact(eq_sym V).
- intro X;rewrite X in V.
assert(E:=equal_limb_values [a;b;c;d] [n2w 0;n2w 0;n2w 0;n2w 0] eq_refl V).
injection E as -> -> -> ->;intros k K;assert(Cases:k=0 \/ k=1 \/ k=2 \/ k=3) by lia;destruct Cases as [->|[->|[->| ->]]];assumption.
Qed.
Lemma scan_full_leading {F} (s t:state 64 F) base d v x: d<13 ->
slot_number s base d x -> zero_suffix s base (d+1) ->known_degree s base v ->memory t=memory s ->
(x=0 /\ degree_certificate t base d v) \/ (x<>0 /\v=ValWord(n2w d)).
Proof.
intros Cap Slot High K Mem;pose proof(slot_number_empty s base d x Slot) as Empty.
destruct(N.eq_dec x 0) as [Z|NZ].
- left;split;[exact Z|apply(narrow_degree s t base d v Mem);[|exact K]].
intros j k J B;destruct(N.eq_dec d j) as [<-|Diff];[apply(proj2 Empty Z);exact B|apply High;lia].
- right;split;[exact NZ|]. assert(Full:~empty_slot s base d) by (intro H;apply NZ;apply Empty;exact H).
destruct K as [(V & All)|(j & Bound & -> & Nonzero & Tail)].
+ exfalso;apply Full;intros k Kb;apply All;lia.
+ assert(j=d) by (destruct (N.lt_trichotomy j d) as [Less|[Same|More]];[exfalso;apply Full;intros k Kb;apply Tail;lia|exact Same|exfalso;apply Nonzero;intros k Kb;apply High;lia]).
subst j;reflexivity.
Qed.
End Qz497.

Module Qz498.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Theorem division_full_tail {F} (s t:state 64 F) dst src d n q lead top :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) -> n<=d<13 ->
local_number s (strlit "cf") q -> slot_number s src n lead ->slot_number s dst d top ->
array_disjoint dst src ->accessible_coefficients s dst ->q<bn_prime ->bn_mul q lead=top mod bn_prime ->
zero_suffix s dst (d+1) ->evaluate(division_tail,s)=(None,t) ->
exists v,locals t=locals s |+ (strlit "d0",v) /\slot_number t src n lead /\
slot_number t dst d (leading_remainder top) /\ zero_suffix t dst (d+1) /\
((leading_remainder top=0 /\degree_certificate t dst d v) \/ (leading_remainder top<>0 /\v=ValWord(n2w d))).
Proof.
intros C D S D0 D1 Bound Qn Lead Top Apart Access Q Product High E.
destruct(seq_done _ _ _ _ E) as (u & Sub & Deg).
destruct(submul_call_entry s u dst src d n q C D S D0 D1 (proj1 Bound) Qn Sub) as (ent & fin & ret & Args & Db & Me & Run & Mu & Loc).
assert(Sum:d-n+n=d) by lia.
assert(Lead':slot_number ent src n lead) by (apply(slot_memory s);assumption).
assert(Top':slot_number ent dst (d-n+n) top) by (rewrite Sum;apply(slot_memory s);assumption).
destruct(full_submul_return ent fin dst src (d-n) n q lead top ret Args Db Lead' Top' ltac:(lia) Apart Q Run) as (Val & Above).
rewrite Sum,Product in Val;unfold sub_coefficient in Val;replace(top <? top mod bn_prime) with false in Val by (symmetry;apply N.ltb_ge,N.Div0.mod_le).
rewrite Sum in Above.
assert(HighU:zero_suffix u dst (d+1)).
{ intros j k J K;unfold coefficient_cell;rewrite Mu;change(coefficient_cell fin dst j k=panSem.Word(n2w 0)).
rewrite Above by lia;unfold coefficient_cell;rewrite Me;apply High;lia. }
assert(Lfin:slot_number fin src n lead).
{ apply(slot_cells_transfer ent);[|exact Lead'];intros k K;apply(outside_array_return ent fin dst src (d-n) n q ret _ Args Db ltac:(lia));[intros;apply Apart;lia|exact Run]. }
assert(Au:accessible_coefficients u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert(Du:has_word u (strlit "r0") dst) by(unfold has_word;rewrite Loc;exact D).
destruct(assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
assert(U:slot_number u dst d (leading_remainder top)) by (apply(slot_memory fin);assumption).
exists v;rewrite Loc in Slots;split;[exact Slots|split;[apply(slot_memory fin);[exact(eq_trans Mt Mu)|exact Lfin]|]].
split;[apply(slot_memory u);assumption|split;[unfold zero_suffix,coefficient_cell in *;rewrite Mt;exact HighU|]].
exact(scan_full_leading u t dst d v _ (proj2 Bound) U HighU Know Mt).
Qed.
End Qz498.

Module Qz499.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Theorem full_division_iteration {F} (s t:state 64 F) dst src qbase d n lead top inverse :
code s=guest_table -> has_word s (strlit "r0") dst -> has_word s (strlit "r1") src ->
has_word s (strlit "q") qbase -> has_word s (strlit "d0") (n2w d) -> has_word s (strlit "d1") (n2w n) ->
FLOOKUP(locals s)(strlit "linv")=Some inverse -> fq_inv_result lead inverse ->
n<=d<13 -> slot_number s src n lead -> slot_number s dst d top ->
array_disjoint dst src -> array_disjoint qbase dst -> array_disjoint qbase src ->
accessible_coefficients s dst -> zero_suffix s dst (d+1) ->
evaluate(division_iteration,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ slot_number t src n lead /\slot_number t dst d (leading_remainder top) /\zero_suffix t dst (d+1) /\
((leading_remainder top=0 /\degree_certificate t dst d v) \/ (leading_remainder top<>0 /\v=ValWord(n2w d))) /\
exists k, number inverse k /\ bn_mul (leading_remainder top) k=0.
Proof.
intros C D S Q D0 D1 LInv Inv Bound Lead Top Apart Qd Qs Access High E.
assert(L:lead<montgomery_radix) by(destruct Lead as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
assert(T:top<montgomery_radix) by(destruct Top as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
destruct(inverse_leading_residue lead top inverse Inv T L) as (x & X & Xb & Cancel & Stuck).
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,LInv in Args;injection Args as <-.
pose proof(multiply_mixed_arguments st z top x p ls sh cf tv inverse Tn X (or_intror Xb) C Look Mul) as Cf.
assert (Mz:memory z=memory s).
{ change (code st) with (code s) in Look;rewrite C in Look;exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock st)) z _ C Mul)). }
set (sc:=set_var (strlit "cf") cf (set_locals (locals st) z)) in *.
destruct (seq_done _ _ _ _ Tail) as (mid & Store & End).
assert (Inputs:has_word sc (strlit "q") qbase /\ has_word sc (strlit "d0") (n2w d) /\ has_word sc (strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as (Qc & Dc & Nc & Fc).
assert (Same:forall base,array_disjoint qbase base -> same_coefficients s mid base).
{ intros base Ab j k J K;rewrite (quotient_store_frame sc mid qbase d n cf (bn_mul top x) Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold coefficient_cell;cbn [sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct (Qz4d.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).
destruct (division_full_tail mid fin dst src d n (bn_mul top x) lead top Cm Md Ms M0 M1 Bound Mn
(slot_cells_transfer s mid src n lead (fun k K=>Same src Qs n k ltac:(lia) K) Lead)
(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)
Apart Ac (proj1(bn_mul_mixed top x T (number_radix _ _ X) (or_intror Xb))) Cancel
(zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as (v & Loc & Lf & Vf & Hf & Cases).
exists v;split;[|split;[exact Lf|split;[exact Vf|split;[exact Hf|split;[exact Cases|exists x;auto]]]]].
cbn [leave_local set_locals locals];rewrite !FLOOKUP_pan_res_var_thm,Loc,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz499.

Module Qz49a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Definition stalled_context {F} (s:state 64 F) dst src qb d n lead top inverse:=
code s=guest_table /\has_word s (strlit "r0") dst /\has_word s (strlit "r1") src /\
has_word s (strlit "q") qb /\has_word s (strlit "d0") (n2w d) /\has_word s (strlit "d1") (n2w n) /\
FLOOKUP(locals s)(strlit "linv")=Some inverse /\slot_number s src n lead /\slot_number s dst d top /\
accessible_coefficients s dst /\zero_suffix s dst (d+1).
Theorem stalled_division_no_exit {F} (s t:state 64 F) dst src qb d n lead top inverse:
n<=d<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
leading_remainder top=top ->top<>0 ->stalled_context s dst src qb d n lead top inverse ->
evaluate(While division_guard division_iteration,s)=(None,t) ->False.
Proof.
intros Bound Inv Apart Qd Qs Fixed NZ.
remember(clock s) as fuel eqn:Fuel;revert s Fuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s Fuel (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(small_signed_guard s d n ltac:(lia) ltac:(lia) D0 D1) in E.
rewrite(proj2(N.leb_le n d)(proj1 Bound)) in E.
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct(evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof(falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct(full_division_iteration (dec_clock s) u dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as (v & D0' & Lead' & Top' & High' & Cases & _).
rewrite Fixed in Top',Cases;destruct Cases as [[Z _]|[_ ->]];[contradiction|].
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply(IH (clock u) ltac:(lia) u eq_refl);[|exact E].
unfold stalled_context;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
repeat match goal with |- has_word _ (strlit "d0") _ /\ _=>split;[exact D0'|]
| |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
End Qz49a.

Module Qz49b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Import Qz49a.
Theorem returning_division_decreases {F} (s t final:state 64 F) dst src qb d n lead top inverse:
n<=d<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
stalled_context s dst src qb d n lead top inverse ->
evaluate(division_iteration,dec_clock s)=(None,t) ->
evaluate(While division_guard division_iteration,t)=(None,final) ->
exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\degree_certificate t dst d v /\
slot_number t src n lead /\slot_number t dst d 0.
Proof.
intros Bound Inv Apart Qd Qs (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) Run Tail.
destruct(full_division_iteration (dec_clock s) t dst src qb d n lead top inverse C D S Q D0 D1 Linv Inv Bound Lead Top Apart Qd Qs Access High Run)
as (v & D0' & Lead' & Top' & High' & Cases & _).
destruct Cases as [[Zero Cert]|[NZ ->]].
- exists v;rewrite Zero in Top';auto.
- exfalso;apply(stalled_division_no_exit t final dst src qb d n lead (leading_remainder top) inverse Bound Inv Apart Qd Qs (leading_remainder_fixed top) NZ);[|exact Tail].
unfold stalled_context;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)|].
repeat match goal with |- has_word _ (strlit "d0") _ /\ _=>split;[exact D0'|]
| |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lead'|split;[exact Top'|split;[|exact High']]].
destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
End Qz49b.

Module Qz49c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Import Qz49a.
Import Qz49b Qz14a Qz1d2 Qz7b Qzc Qz10 Qzd2 Qz17.


Definition full_context {F} (s:state 64 F) dst src qb n lead inverse :=
mapped s /\ has_word s (strlit "r0") dst /\ has_word s (strlit "r1") src /\ has_word s (strlit "q") qb /\
has_word s (strlit "d1") (n2w n) /\ FLOOKUP(locals s)(strlit "linv")=Some inverse /\
slot_number s src n lead /\ accessible_coefficients s dst.
Lemma arbitrary_slot {F} (s:state 64 F) base d :exists top,slot_number s base d top.
Proof.
exists(limbs_value [limb_at s base d 0;limb_at s base d 1;limb_at s base d 2;limb_at s base d 3]).
do 4 eexists;split;[reflexivity|repeat split;apply every_slot_word].
Qed.
End Qz49c.

Module Qz49d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Import Qz49a.
Import Qz49b Qz14a Qz1d2 Qz7b Qzc Qz10 Qzd2 Qz17.
Import Qz49c.
Theorem full_division_exit {F} (s t:state 64 F) dst src qb n lead inverse value :
n<13 -> fq_inv_result lead inverse -> array_disjoint dst src -> array_disjoint qb dst -> array_disjoint qb src ->
full_context s dst src qb n lead inverse -> FLOOKUP(locals s)(strlit "d0")=Some value -> degree_certificate s dst 13 value ->
evaluate(While division_guard division_iteration,s)=(None,t) ->
full_context t dst src qb n lead inverse /\ exists v,FLOOKUP(locals t)(strlit "d0")=Some v /\ degree_certificate t dst n v.
Proof.
intros Cap Inv Apart Qd Qs;remember (clock s) as fuel eqn:Fuel;revert s value Fuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s value Fuel Ctx D0 Cert E;destruct Ctx as (M & D & S & Q & D1 & LX & Lead & Ac).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct Cert as [(-> & Zero)|(d & Db & -> & NZ & High)].
- rewrite (sentinel_guard s n Cap D0 D1) in E;change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead Ac)))))))|eexists;split;[exact D0|left;auto]].
- rewrite (small_signed_guard s d n Db Cap D0 D1) in E;destruct (N.leb_spec n d) as [Active|Exit].
2:{ change ((@None (result 64),s)=(None,t)) in E;injection E as <-;split;[exact (conj M (conj D (conj S (conj Q (conj D1 (conj LX (conj Lead Ac)))))))|exists (ValWord(n2w d));split;[exact D0|right;exists d;auto]]. }
change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct (clock s=?0) eqn:Live;[discriminate E|apply N.eqb_neq in Live];rewrite fix_clock_evaluate in E.
destruct (evaluate(division_iteration,dec_clock s)) as [[res|] u] eqn:Run.
{ pose proof (falls_through_sound division_iteration eq_refl (dec_clock s) u (Some res) Run) as No;destruct res;contradiction || discriminate E. }
destruct(arbitrary_slot s dst d) as (top & Top).
assert(Context:stalled_context s dst src qb d n lead top inverse) by (unfold stalled_context;repeat first [assumption|exact(proj1 M)|split]).
destruct(returning_division_decreases s u t dst src qb d n lead top inverse (conj Active Db) Inv Apart Qd Qs Context Run E)
as (v & V & Next & Lu & Cleared).
pose proof(evaluate_clock _ _ _ _ Run) as Time;cbn [clock dec_clock set_clock] in Time.
apply (IH (clock u) ltac:(lia) u v eq_refl);[|exact V|apply (ranked_degree_weaken u dst d 13 v);[lia|exact Next]|exact E].
split;[exact (mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _ =>split;[unfold has_word;rewrite (framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite (framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact LX|].
split;[exact Lu|].
destruct (evaluate_invariants _ _ _ _ Run) as (Dom & _);unfold accessible_coefficients;rewrite Dom;exact Ac.
Qed.
End Qz49d.

Module Qz49e.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz49c Qz49d.
Definition full_rotation_inputs {F} (s:state 64 F) n:=exists a b qb x y tmp lead inv v,
n<13 /\fq_inv_result lead inv /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
full_context s a b qb n lead inv /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Definition full_before_lead {F} (s:state 64 F) n:=exists a b qb x y tmp lead v,
mapped s /\has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "d1")(n2w n) /\FLOOKUP(locals s)(strlit "d0")=Some v /\degree_certificate s a 13 v /\
n<13 /\0<lead /\slot_number s b n lead /\
accessible_coefficients s a /\array_disjoint a b /\array_disjoint qb a /\array_disjoint qb b /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
w2n tmp+416<dimword 64 /\w2n a+416<dimword 64 /\separated_ranges tmp a.
Lemma full_inverse_bind {F} (s u:state 64 F) n:
full_before_lead s n ->caller_path reduction_site_mark reduce_then_rotate u read_lead s ->full_rotation_inputs u n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Path.
unfold read_lead in Path;inversion Path;subst.
unfold inverse_bind in H7;inversion H7;subst.
pose proof(marked_entry _ _ _ _ _ H14 eq_refl) as Same;subst u.
assert(Num:number v0 lead).
{ apply(loaded_slot s (indexed_address (strlit "r1")(strlit "d1") 32) b n lead v0);[rewrite(indexed_eval _ _ _ _ _ 32 B D1);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Slot|exact H5]. }
destruct H9 as (vs & Args & Look & _);cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
pose proof(proj1 M) as Code.
assert(Decl:FLOOKUP guest_table(strlit "fq_inv")=Some([(strlit "a",quad_shape)],(function_body guestFn_fq_inv,quad_shape))) by (vm_compute;reflexivity).
unfold lookup_code in Look;change(code(set_var _ _ s)) with (code s) in Look;rewrite Code,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of H11 with evaluate(_,?st)=_=>set (entry:=st) in H11 end.
assert(Answer:fq_inv_result lead v1) by (apply(fq_inv_answer entry mid lead v1 Code);[exists v0;split;[reflexivity|exact Num]|lia|exact H11]).
assert(Mem:memory mid=memory s) by (exact(f_equal fst (@arithmetic_body_sound F _ (arithmetic_functions_sound 9) _ inverse_data entry mid _ Code H11))).
set (u:=set_var(strlit "linv") v1 (set_locals(locals(set_var(strlit "lead") v0 s))mid)).
assert(Dom:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ H11)).
assert(UM:mapped u) by exact(mapped_preserved _ _ _ _ H11 (M:mapped entry)).
assert(Cells:forall base,same_coefficients s u base).
{ intros base j k J K;unfold coefficient_cell;change(memory u) with (memory mid);rewrite Mem;reflexivity. }
assert(Degree':degree_certificate u a 13 v).
{ unfold degree_certificate,zero_suffix,empty_slot,coefficient_cell in Degree|-*;change(memory u) with (memory mid);rewrite Mem;exact Degree. }
exists a,b,qb,x,y,tmp,lead,v1,v;split;[exact N|split;[exact Answer|split;[exact AB|split;[exact QA|split;[exact QB|]]]]].
assert(Slots:forall key,key<>strlit "linv" ->key<>strlit "lead" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key I L;unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- unfold full_context;split;[exact UM|];unfold has_word;repeat first [solve[unfold accessible_coefficients;rewrite Dom;exact Acc]|split|rewrite Slots by discriminate;assumption|exact eq_refl|exact (slot_memory s u b n lead Mem Slot)|apply(reduced_transfer s u _ (Cells _));assumption|unfold accessible_coefficients in *;rewrite Dom;exact Acc].
- split;[rewrite Slots by discriminate;exact D0|split;[exact Degree'|]].
unfold has_word;repeat first [split|rewrite Slots by discriminate;assumption|assumption].
Qed.
End Qz49e.

Module Qz49f.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz49e Qz49c Qz32e.
Lemma full_clearing_preserves_lead {F} (s t:state 64 F) n:
full_before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
evaluate(clear_quotient,s)=(None,t) ->full_before_lead t n.
Proof.
intros (a & b & qb & x & y & tmp & lead & v & M & A & B & Q & D1 & D0 & Degree & N & Pos & Slot & Acc & AB & QA & QB & X & Y & Tmp & Tr & Ar & Sep) Layout E.
destruct(Layout a b qb A B Q) as (Align & Room & Br & Sa & Sb).
destruct(quotient_clear_cells _ _ qb (proj1 M) Q Align Room E) as (Loc & Cells).
pose proof(Cells a Ar Sa) as Ca;pose proof(Cells b Br Sb) as Cb.
exists a,b,qb,x,y,tmp,lead,v;split;[exact(mapped_preserved _ _ _ _ E M)|].
unfold has_word in *;rewrite Loc.
repeat first [assumption|exact(degree_stable s t a 13 v ltac:(lia) Ca Degree)|exact(slot_cells_transfer s t b n lead (fun k K=>Cb n k N K) Slot)|
solve[unfold accessible_coefficients;rewrite(proj1(evaluate_invariants _ _ _ _ E));exact Acc]|split].
Qed.
Lemma full_clear_and_bind {F} (s u:state 64 F) n:full_before_lead s n ->
(forall a b qb,has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->has_word s (strlit "q") qb ->
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n b+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b) ->
caller_path reduction_site_mark reduce_then_rotate u clearing_lead s ->full_rotation_inputs u n.
Proof.
intros Data Layout Path;unfold clearing_lead in Path;inversion Path;subst.
eapply full_inverse_bind;[eapply full_clearing_preserves_lead;[exact Data|exact Layout|eassumption]|eassumption].
Qed.
Definition full_pass_arrays {F} (s:state 64 F):=exists a b qb x y tmp,
has_word s (strlit "r0") a /\has_word s (strlit "r1") b /\has_word s (strlit "q") qb /\
has_word s (strlit "s0") x /\has_word s (strlit "s1") y /\has_word s (strlit "tmp") tmp /\
accessible_coefficients s a /\accessible_coefficients s b /\
aligned 3 qb /\w2n qb+416<=dimword 64 /\w2n a+416<dimword 64 /\w2n b+416<dimword 64 /\
w2n tmp+416<dimword 64 /\separated_ranges qb a /\separated_ranges qb b /\separated_ranges a b /\separated_ranges tmp a.
Local Opaque euclid_pass reduce_then_rotate clearing_lead dividend_scan guest_table evaluate.
Theorem full_pass_rotation {F} (s u:state 64 F):
mapped s ->full_pass_arrays s ->caller_path reduction_site_mark reduce_then_rotate u euclid_pass s ->
exists n,full_rotation_inputs u n.
Proof.
intros M (a & b & qb & x & y & tmp & A & B & Q & X & Y & T & Aa & Ab & Align & Rq & Ar & Br & Tr & Qa & Qb & Apart & Sep) Path.
rewrite pass_scan_shape in Path.
destruct(observed_degree_bind _ _ _ _ _ b M B Ab Path) as (d1 & s1 & Guard & Deg1 & Mem1 & Dom1 & Loc1 & M1).
destruct(guard_path _ _ Guard) as (G & Tail).
assert(Have1:FLOOKUP(locals s1)(strlit "d1")=Some d1) by (rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
destruct Deg1 as [[Zero _]|(n & Small & -> & NZ & _)].
{ rewrite Zero in Have1;contradiction(guard_rejects_empty _ _ Have1 G). }
assert(A1:has_word s1 (strlit "r0") a) by (unfold has_word;rewrite Loc1,FLOOKUP_UPDATE;exact A).
assert(Ac1:accessible_coefficients s1 a) by (unfold accessible_coefficients;rewrite Dom1;exact Aa).
destruct(observed_degree_bind _ _ _ _ _ a M1 A1 Ac1 Tail) as (v & st & Rest & Degree & Mem & Dom & Loc & Map).
assert(Data:memory st=memory s) by congruence.
assert(Keys:forall k,k<>strlit "d1" ->k<>strlit "d0" ->FLOOKUP(locals st)k=FLOOKUP(locals s)k).
{ intros k K1 K0;rewrite Loc,Loc1,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Qst:has_word st (strlit "q") qb) by (unfold has_word;rewrite Keys by discriminate;exact Q).
assert(Ast:has_word st (strlit "r0") a) by (unfold has_word;rewrite Keys by discriminate;exact A).
assert(Bst:has_word st (strlit "r1") b) by (unfold has_word;rewrite Keys by discriminate;exact B).
exists n;eapply full_clear_and_bind;[| |exact Rest].
- destruct(arbitrary_slot s b n) as (lead & Slot).
assert(Pos:0<lead) by (destruct(N.eq_dec lead 0);[exfalso;exact(NZ (proj2(numbered_slot_empty _ _ _ _ Slot) e))|lia]).
assert(Cells:forall base,same_coefficients s st base) by (intros base j k J K;unfold coefficient_cell;rewrite Data;reflexivity).
exists a,b,qb,x,y,tmp,lead,v;split;[exact Map|split;[exact Ast|split;[exact Bst|split;[exact Qst|]]]].
split;[unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact Have1|split;[rewrite Loc,FLOOKUP_UPDATE;reflexivity|]].
split;[exact(degree_stable s1 st a 13 v ltac:(lia) (fun j k J K=>ltac:(unfold coefficient_cell;rewrite Mem;reflexivity)) Degree)|].
assert(Access:accessible_coefficients st a) by (unfold accessible_coefficients;rewrite Dom,Dom1;exact Aa).
repeat first [assumption|exact(slot_memory s st b n lead Data Slot)|
solve[apply array_disjoint_ranges;unfold separated_ranges in *;lia]|solve[unfold has_word;rewrite Keys by discriminate;assumption]|split].
- intros a' b' qb' A' B' Q';unfold has_word in Ast,Bst,Qst,A',B',Q';rewrite Ast in A';rewrite Bst in B';rewrite Qst in Q';injection A' as <-;injection B' as <-;injection Q' as <-;auto.
Qed.
End Qz49f.

Module Qz4a0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz64 Qz137 Qz12a Qz12f Qz133 Qz130 Qz132.
Import Qz138 Qz493 Qz492 Qz491.
Import Qz494 Qzde.
Import Logic.Classical_Pred_Type.
Import Qz495.
Theorem zero_submul_memory_return {F} (s t:state 64 F) dst src shift n ret :
division_args s dst src shift 0 -> has_word s (strlit "db") (n2w n) -> shift+n<13 ->
(forall i,i<=n ->exists a b,slot_number s src i a /\ slot_number s dst (shift+i) b) ->
evaluate(function_body guestFn_fq_poly_submul,s)=(Some(panSem.Return ret),t) -> memory t=memory s.
Proof.
intros Args Db Cap Slots Run.
set(P:=fun (_:N) (u:state 64 F)=>division_args u dst src shift 0 /\ memory u=memory s).
assert(Start:P 0 (set_var (strlit "i") (ValWord(n2w 0)) s)).
{ split;[|reflexivity];destruct Args as (C & A & B & Sh & v & V & Val).
unfold division_args,local_number,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists v;auto. }
assert(Step:forall i (u v:state 64 F),i<=n -> has_word u (strlit "i") (n2w i) -> P i u ->
evaluate(snd submul_loop,dec_clock u)=(None,v) -> P (i+1) v).
{ intros i u v Active I [Ar Mem] Body;split;[exact(submul_step_args _ _ _ _ _ _ Ar Body)|].
destruct(Slots i Active) as (a & b & Src & Dst).
transitivity(memory u);[|exact Mem].
exact(zero_submul_memory_step (dec_clock u) v dst src shift i a b Ar I
(slot_memory s (dec_clock u) src i a Mem Src) (slot_memory s (dec_clock u) dst (shift+i) b Mem Dst) ltac:(lia) Body). }
destruct (submul_routine_fold n P s t ret ltac:(lia) Db Start Step Run) as (last & [_ Preserved] & End).
exact(eq_trans End Preserved).
Qed.
End Qz4a0.

Module Qz4a1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Import Qz49a.
Import Qz49b Qz14a Qz1d2 Qz7b Qzc Qz10 Qzd2 Qz17.
Import Qz49c Qz4a0.
Lemma zero_division_tail {F} (s t:state 64 F) dst src d n:
code s=guest_table ->has_word s (strlit "r0") dst ->has_word s (strlit "r1") src ->
has_word s (strlit "d0") (n2w d) ->has_word s (strlit "d1") (n2w n) ->n<=d<13 ->
local_number s (strlit "cf") 0 -> accessible_coefficients s dst ->
~empty_slot s dst d -> zero_suffix s dst (d+1) ->evaluate(division_tail,s)=(None,t) ->
memory t=memory s /\locals t=locals s.
Proof.
intros C D S D0 D1 Bounds Q Access NZ High End.
destruct(seq_done _ _ _ _ End) as (u & Sub & Deg).
destruct(submul_call_entry s u dst src d n 0 C D S D0 D1 (proj1 Bounds) Q Sub) as (ent & fin & ret & Args & Db & Me & R & Mu & Loc).
assert(P:memory fin=memory ent).
{ apply(zero_submul_memory_return ent fin dst src (d-n) n ret Args Db ltac:(lia));[|exact R].
intros j J;destruct(arbitrary_slot ent src j) as [a A];destruct(arbitrary_slot ent dst (d-n+j)) as [b B];exists a,b;auto. }
assert(M:memory u=memory s) by (rewrite Mu,P,Me;reflexivity).
assert(Au:accessible_coefficients u dst).
{ destruct(evaluate_invariants _ _ _ _ Sub) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access. }
assert(Du:has_word u (strlit "r0") dst) by(unfold has_word;rewrite Loc;exact D).
destruct(assigned_degree u t _ dst (eq_trans(evaluate_code_invariant _ _ _ _ Sub) C) Du Au Deg) as (v & Slots & Mt & Know).
rewrite Loc in Slots;split;[exact(eq_trans Mt M)|].
destruct(arbitrary_slot s dst d) as [x X];assert(Xu:slot_number u dst d x) by(apply(slot_memory s);assumption).
assert(HighU:zero_suffix u dst (d+1)) by(unfold zero_suffix,coefficient_cell in *;rewrite M;exact High).
destruct(scan_full_leading u t dst d v x (proj2 Bounds) Xu HighU Know Mt) as [[Z _]|[_ ->]].
- exfalso;apply NZ;exact(proj2(numbered_slot_empty s dst d x X) Z).
- rewrite Slots;apply fmap_eq_flookup;intros key;rewrite FLOOKUP_UPDATE;destruct(decide _) as [Same|Diff];[subst key;symmetry;exact D0|reflexivity].
Qed.
End Qz4a1.

Module Qz4a2.
Import Base Classical.
Import string.
Import finite_map.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz51 Qz52.
Open Scope N_scope.
Import Qz50.
Definition ambient {F} (s:state 64 F):=(globals s,ffi s,top_addr s).
Definition ambient_preserved {F} (p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) ->ambient t=ambient s.
Definition ambient_call {F} f:=forall (vs:list(v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->@ambient_preserved F pc.
Definition ambient_env {F} allow:=forall f,allow f=true ->@ambient_call F f.
Definition ambient_atom(p:prog 64):=match p with
|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Break|panLang.Continue|panLang.Return _|Raise _ _=>true|_=>false end.
Local Opaque evaluate guest_table.
Lemma atomic_ambient {F} p:ambient_atom p=true ->@ambient_preserved F p.
Proof.
destruct p;intro H;cbn [ambient_atom] in H;try discriminate H;
try match type of H with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k;try discriminate H end;
intros s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Fixpoint ambient_check (allow:mlstring->bool) (p:prog 64) :=
match p with
| panLang.Primitive _ _ _=>true
| panLang.Call (Some(None,None)) f _|panLang.Call None f _|panLang.Call (Some(Some(Local,_),None)) f _=>allow f
| Seq p q | If _ p q=>ambient_check allow p && ambient_check allow q
| Dec _ _ _ p|While _ p=>ambient_check allow p
| DecCall _ _ f _ p=>allow f && ambient_check allow p
| _=>ambient_atom p end.
Lemma ambient_check_sound {F} allow (env:@ambient_env F allow) p :
ambient_check allow p=true -> @ambient_preserved F p.
Proof.
induction p;try solve [apply atomic_ambient].
all:cbn [ambient_check];intros A st t r C E.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp A (set_locals _ st) _ _ C B).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [o u] eqn:B;pose proof (IHp1 P _ _ _ C B) as D;destruct o;[injection E as <- <-;exact D|].
rewrite (IHp2 Q _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 P _ _ _ C E)|exact (IHp2 Q _ _ _ C E)].
- exact (@while_preserves_observation F _ ambient _ _ (IHp A) _ _ _ C E).
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate A.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
all:rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
all:destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ A _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as D.
all:destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in A as [P Q];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [o u] eqn:B;pose proof (env _ P _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as D.
destruct o as [res|];[destruct res|];try solve [injection E as <- <-;exact D].
destruct (_ && _)%bool;[|injection E as <- <-;exact D];destruct (evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
exact (eq_trans (IHp Q (set_var m v (set_locals (locals st) u)) _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) Y) D).
Qed.
Fixpoint ambient_routine (depth:nat) name :=
match depth with O=>false|S k=> match FLOOKUP guest_table name with
|Some(_,(p,_))=>ambient_check (ambient_routine k) p|None=>false end end.
Theorem ambient_routines_sound {F} k : @ambient_env F (ambient_routine k).
Proof.
induction k as [|k IH];intros f Safe;[discriminate Safe|];cbn [ambient_routine] in Safe.
destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Safe].
intros vs q ls shape Look;unfold lookup_code in Look;rewrite D in Look;destruct (_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
exact (ambient_check_sound _ IH _ Safe).
Qed.
Import Qz13d.
Lemma division_ambient {F}:@ambient_preserved F division_iteration.
Proof. apply(ambient_check_sound _ (ambient_routines_sound 10));vm_compute;reflexivity. Qed.
End Qz4a2.

Module Qz4a3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Import Qz49a.
Import Qz49b Qz14a Qz1d2 Qz7b Qzc Qz10 Qzd2 Qz17.
Import Qz49c Qz4a0.
Import Qz154 Qz4a2.
Lemma zero_quotient_store {F} (s t:state 64 F) qb d n cf:
has_word s(strlit "q") qb ->has_word s(strlit "d0")(n2w d) ->has_word s(strlit "d1")(n2w n) ->
n<=d<13 ->FLOOKUP(locals s)(strlit "cf")=Some cf ->number cf 0 ->
evaluate(panLang.Store quotient_address (Var Local(strlit "cf")),s)=(None,t) ->
slot_number t qb (d-n) 0 /\ (empty_slot s qb (d-n) -> memory t=memory s).
Proof.
intros Q D Nn Bound V Num Store.
assert(Sub:(n2w d-n2w n:word 64)%w=n2w(d-n)).
{ replace d with ((d-n)+n) at 1 by lia;rewrite <-word_add_n2w;stack_removeProof.wring. }
assert(At:eval s quotient_address=Some(ValWord(qb+n2w(32*(d-n)))%w)).
{ cbn [quotient_address difference_expr eval extra.OPT_MMAP];rewrite Q,D,Nn.
change (Some(ValWord(qb+(((n2w d-n2w n)*n2w 32)+n2w 0))%w)=Some(ValWord(qb+n2w(32*(d-n)))%w));rewrite Sub,(proj1 WORD_ADD_0),word_mul_n2w,N.mul_comm;reflexivity. }
split;[exact(stored_slot_number s t quotient_address (Var Local(strlit "cf")) qb (d-n) 0 cf ltac:(lia) At V Num Store)|intro Empty].
destruct Num as (a & b & c & e & -> & Val);pose proof(zero_quad_digits a b c e Val) as Zero;injection Zero as -> -> -> ->.
apply functional_extensionality;intro addr;rewrite(store_coefficient_effect s t quotient_address (Var Local(strlit "cf")) qb _ _ _ _ _ At V Store addr).
set(slot:=d-n) in *;cbn [limb_writes written_value];repeat rewrite <-N.add_assoc.
pose proof(Empty 0 ltac:(lia)) as A;pose proof(Empty 1 ltac:(lia)) as B;pose proof(Empty 2 ltac:(lia)) as C;pose proof(Empty 3 ltac:(lia)) as H.
unfold coefficient_cell in A,B,C,H;rewrite N.add_0_r in A;change(8*1) with 8 in B;change(8*2) with 16 in C;change(8*3) with 24 in H.
repeat match goal with |-context[if decide ?P then _ else _]=>destruct(decide P) end;subst;try congruence.
all:symmetry;assumption.
Qed.
Lemma ambient_recover {F} p (s t:state 64 F):@ambient_preserved F p ->code s=guest_table ->
evaluate(p,s)=(None,t) ->locals t=locals s ->memory t=memory s ->t=set_clock(clock t)s.
Proof.
intros A C Run Loc Mem;pose proof(A s t None C Run) as Ambient;destruct(evaluate_invariants _ _ _ _ Run) as (Dom & Sh & Be & E & Base & Struct & Code & _).
destruct s,t;unfold ambient in Ambient;cbn in *;injection Ambient;intros;subst;reflexivity.
Qed.
End Qz4a3.

Module Qz4a4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz49a Qz49c Qz4a1 Qz4a3 Qz154 Qz4a2.
Theorem stalled_iteration_effect {F} (s t:state 64 F) dst src qb d n lead top inverse:
stalled_context s dst src qb d n lead top inverse ->n<=d<13 ->fq_inv_result lead inverse ->
array_disjoint qb dst ->leading_remainder top=top ->top<>0 ->
evaluate(division_iteration,s)=(None,t) ->
empty_slot t qb (d-n) /\ (empty_slot s qb (d-n) ->t=set_clock(clock t)s).
Proof.
intros (C & D & S & Q & D0 & D1 & Linv & Lead & Top & Access & High) Bound Inv Qd Fixed NZ E;pose proof E as Original.
assert(L:lead<montgomery_radix) by(destruct Lead as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
assert(T:top<montgomery_radix) by(destruct Top as (a & b & c & e & <- & _);exact(limbs_below_modulus [a;b;c;e])).
destruct(inverse_leading_residue lead top inverse Inv T L) as (x & X & Xb & Cancel & Stuck);rewrite Fixed in Stuck.
destruct (normal_decl _ _ _ _ _ _ E) as (tv & u & Read & Bind & ->).
assert (Tn:number tv top).
{ apply (loaded_slot s (indexed_address (strlit "r0") (strlit "d0") 32) dst d top tv);[rewrite (indexed_eval _ _ _ _ _ 32 D D0);unfold indexed_word;rewrite word_mul_n2w,N.mul_comm;reflexivity|exact Top|exact Read]. }
set (st:=set_var (strlit "top") tv s) in *.
destruct (normal_bind _ _ _ _ _ _ _ Bind) as (vs & p & ls & sh & cf & z & fin & Args & Look & Mul & Tail & ->).
cbn [extra.OPT_MMAP eval st set_var set_locals locals] in Args;rewrite !FLOOKUP_UPDATE,Linv in Args;injection Args as <-.
pose proof(multiply_mixed_arguments st z top x p ls sh cf tv inverse Tn X (or_intror Xb) C Look Mul) as Cf.
assert (Mz:memory z=memory s).
{ change (code st) with (code s) in Look;rewrite C in Look;exact (f_equal fst ((proj1 (@fq_arithmetic_frames F)) _ _ _ _ Look (set_locals ls (dec_clock st)) z _ C Mul)). }
set (sc:=set_var (strlit "cf") cf (set_locals (locals st) z)) in *.
destruct (seq_done _ _ _ _ Tail) as (mid & Store & End).
assert (Inputs:has_word sc (strlit "q") qb /\ has_word sc (strlit "d0") (n2w d) /\ has_word sc (strlit "d1") (n2w n) /\ FLOOKUP(locals sc)(strlit "cf")=Some cf).
{ unfold has_word,sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Inputs as (Qc & Dc & Nc & Fc).
assert (Saved:=zero_quotient_store sc mid qb d n cf Qc Dc Nc Bound Fc ltac:(rewrite <-Stuck;exact Cf) Store).
assert (Same:forall base,array_disjoint qb base -> same_coefficients s mid base).
{ intros base Ab j k J K;rewrite (quotient_store_frame sc mid qb d n cf (bn_mul top x) Qc Dc Nc Bound Fc Cf Store base Ab j k J K).
unfold coefficient_cell;cbn [sc memory set_var set_locals];rewrite Mz;reflexivity. }
destruct (Qz4d.store_keeps_bindings _ _ _ _ Store) as (Lm & Gm).
assert (Cm:code mid=guest_table) by exact (eq_trans(evaluate_code_invariant _ _ _ _ Store) (eq_trans(evaluate_code_invariant _ _ _ _ Mul) C)).
assert (Ac:accessible_coefficients mid dst).
{ destruct (evaluate_invariants _ _ _ _ Mul) as (Dm & _);destruct (evaluate_invariants _ _ _ _ Store) as (Ds & _).
unfold accessible_coefficients in *;rewrite Ds;change (memaddrs z=memaddrs s) in Dm;change (forall j k,j<13 -> k<4 -> let p:=(dst+n2w(32*j+8*k))%w in aligned 3 p=true /\ memaddrs z p);rewrite Dm;exact Access. }
assert (Slots:has_word mid (strlit "r0") dst /\ has_word mid (strlit "r1") src /\ has_word mid (strlit "d0") (n2w d) /\ has_word mid (strlit "d1") (n2w n) /\ local_number mid (strlit "cf") (bn_mul top x)).
{ unfold has_word,local_number;rewrite Lm;unfold sc,st;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;repeat split;auto;exists cf;auto. }
destruct Slots as (Md & Ms & M0 & M1 & Mn).

assert(Mn0:local_number mid (strlit "cf") 0) by(rewrite <-Stuck;exact Mn).
assert(Tmid:slot_number mid dst d top) by(exact(slot_cells_transfer s mid dst d top (fun k K=>Same dst Qd d k (proj2 Bound) K) Top)).
destruct(zero_division_tail mid fin dst src d n Cm Md Ms M0 M1 Bound Mn0 Ac
ltac:(intro Z;apply NZ;apply(numbered_slot_empty mid dst d top Tmid);exact Z)
(zero_transfer s mid dst (d+1) (Same dst Qd) High) End) as [SameMem SameLoc].
destruct Saved as [Cleared Id];split.
- apply(proj2(numbered_slot_empty _ _ _ _ (slot_memory mid fin qb (d-n) 0 SameMem Cleared)));reflexivity.
- intro Empty;apply(ambient_recover division_iteration s _ division_ambient C Original).
+ apply(undo_binding (strlit "top") tv);apply(undo_binding (strlit "cf") cf);rewrite SameLoc,Lm;reflexivity.
+ change(memory fin=memory s);rewrite SameMem,Id;[exact Mz|].
unfold empty_slot,coefficient_cell in *;cbn [sc set_var set_locals memory];rewrite Mz;exact Empty.
Qed.
End Qz4a4.

Module Qz4a5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz108 Qz109 Qz1 Qz10c.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz114 Qz111 Qz113 Qz10f Qz10d Qz80 Qz102 Qzdd Qze2 Qze1.
Import Qz115 Qz5 Qz3 Qze4 Qz44 Qzff.
Import SourceSemantics.
Local Opaque guest_table.
Import Ast.
Import Qze2 Qze3 Qz100 Qz10b Qz10a Qze0.
Import Qz116 Qz102.
Import Qz117 Qz11a Qz104 Qz105.
Import Qz119 Qz11b Qz101.
Import Qz11c Qz11f Qz118.
Import Qzd7 Qz120 Qz106 Qz11d Qz11e.
Import Qz1b Qz121 Qz122 Qz123 Qz51 Qz3c Qz129 Qz3d Qz52.
Import Qz12a Qz12e Qz12d.
Import Qz12f Qz64 Qz31.
Import Qz49 Qz130 Qz3e Qz131 Qz6f.
Import Qz132 Qz46.
Import Qzd0 Qz133 Qz135 Qz136 Qz6a Qz69 Qz134 Qz103.
Import byte alignment.
Import Qz138 Qz139.
Import Qz13a.

Import Qz13b Qz8c.
Import Qz13c Qz4d.
Import Qz496 Qz495 Qz492 Qz493 Qz491 Qzde.
Import Qz497.
Import Qz498 Qz13d.
Import Qz1d3 Qz499.
Import Qz49c Qz49a Qz4a4 Qz7b Qzc Qz10 Qzd2 Qz17 Qz1f Qz1d2 Qz14a.
Lemma division_reenter {F} (s u t:state 64 F) flag r:
eval s division_guard=Some(ValWord flag) ->flag<>n2w 0 ->0<clock s ->
evaluate(division_iteration,dec_clock s)=(None,u) ->evaluate(While division_guard division_iteration,s)=(r,t) ->
evaluate(While division_guard division_iteration,u)=(r,t).
Proof.
intros G NZ Clock Body Loop;rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite G in Loop;cbn [ValWord] in Loop.
destruct(bool_decide(flag=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|].
destruct(clock s=?0) eqn:L;[apply N.eqb_eq in L;lia|].
cbn [negb] in Loop;rewrite fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
Lemma division_stay {F} (s u:state 64 F) dst src qb n lead inverse:
full_context s dst src qb n lead inverse ->evaluate(division_iteration,dec_clock s)=(None,u) ->
slot_number u src n lead ->full_context u dst src qb n lead inverse.
Proof.
intros (M & D & S & Q & D1 & Linv & L & Access) Run Lu;unfold full_context;split;[exact(mapped_preserved _ _ _ _ Run M)|].
repeat match goal with |- has_word _ ?key _ /\ _=>split;[unfold has_word;rewrite(framed_sound key division_iteration eq_refl _ _ _ Run Logic.I);assumption|] end.
split;[rewrite(framed_sound (strlit "linv") division_iteration eq_refl _ _ _ Run Logic.I);exact Linv|].
split;[exact Lu|];destruct(evaluate_invariants _ _ _ _ Run) as [Dom _];unfold accessible_coefficients in *;rewrite Dom;exact Access.
Qed.
Definition division_phase {F} (s:state 64 F) dst qb n fuel:=
(exists j,division_index s dst j /\fuel=j+2) \/
exists d top,n<=d<13 /\has_word s (strlit "d0")(n2w d) /\zero_suffix s dst (d+1) /\
slot_number s dst d top /\leading_remainder top=top /\top<>0 /\
(fuel=2 \/ (fuel=1 /\empty_slot s qb (d-n))).
Lemma full_division_budget {F} (s:state 64 F) dst src qb n lead inverse fuel body:
(forall st:state 64 F,mapped st -> has_word st (strlit "d1") (n2w n) -> Qzd2.work_at st division_iteration body) ->
n<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
full_context s dst src qb n lead inverse ->division_index s dst fuel ->
Qzd2.work_at s (While division_guard division_iteration)
(let g:=statement_steps(While division_guard division_iteration) in g+(g+body)*15).
Proof.
intros Paid Ncap Inv Apart Qd Qs Start Index r t k E Ok W.
set(P:=fun (u:state 64 F) j=>full_context u dst src qb n lead inverse /\division_phase u dst qb n j /\evaluate(While division_guard division_iteration,u)=(r,t)).
assert(Max:fuel<=13) by(destruct Index as [[-> _]|(d & D & -> & _)];lia).
eapply N.le_trans with(m:=statement_steps(While division_guard division_iteration)+(statement_steps(While division_guard division_iteration)+body)*(fuel+2)).
2:{ set(g:=statement_steps(While division_guard division_iteration));change(g+(g+body)*(fuel+2)<=g+(g+body)*15);nia. }
eapply(ranked_fine_work statement_steps division_guard division_iteration P body);[|split;[exact Start|split;[left;exists fuel;auto|exact E]]|exact E|exact Ok|exact W].
intros st j flag res u (Ctx & Phase & Loop) G NZ Cl Run Nt.
destruct Ctx as (M & D & S & Q & D1 & Linv & L & Acc).
assert(Ctx:full_context st dst src qb n lead inverse) by (unfold full_context;repeat first [assumption|split]).
split;[intros h H;exact(Paid (dec_clock st) M D1 res u h Run Nt H)|].
assert(Pos:0<j) by(destruct Phase as [(i & _ & ->)|(d & a & _ & _ & _ & _ & _ & _ & [->|[-> _]])];lia).
destruct res as [res|];[destruct res;try exact Pos;exfalso;exact(falls_through_sound division_iteration eq_refl (dec_clock st) u _ Run)|].
pose proof(division_reenter st u t flag r G NZ Cl Run Loop) as Again.
destruct Phase as [(i & Index' & ->)|(d & top & Bound & D0 & High & Top & Fixed & Nonzero & Reserve)].
- destruct(division_guard_taken st dst i n flag Ncap Index' D1 G NZ) as (d & Bound & -> & D0 & High).
destruct(arbitrary_slot st dst d) as (top & Top).
destruct(full_division_iteration (dec_clock st) u dst src qb d n lead top inverse (proj1 M) D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as (v & Value & Lu & Tu & Hu & Cases & _).
pose proof(division_stay st u dst src qb n lead inverse Ctx Run Lu) as Stay.
destruct Cases as [[Z Cert]|[Ne ->]].
+ destruct Cert as [(-> & _)|(nd & Less & -> & _ & Above)].
* exists 2;split;[lia|split;[exact Stay|split;[left;exists 0;split;[left;auto|reflexivity]|exact Again]]].
* exists(nd+1+2);split;[lia|split;[exact Stay|split;[left;exists(nd+1);split;[right;exists nd;repeat split;try assumption;lia|reflexivity]|exact Again]]].
+ exists 2;split;[lia|split;[exact Stay|split;[right;exists d,(leading_remainder top);repeat first [assumption|exact(leading_remainder_fixed top)|left;reflexivity|split]|exact Again]]].
- assert(Context:stalled_context (dec_clock st) dst src qb d n lead top inverse) by(unfold stalled_context;repeat first [assumption|exact(proj1 M)|split]).
destruct(stalled_iteration_effect (dec_clock st) u dst src qb d n lead top inverse Context Bound Inv Qd Fixed Nonzero Run) as [Cleared Same].
destruct Reserve as [->|[-> Empty]].
+ destruct(full_division_iteration (dec_clock st) u dst src qb d n lead top inverse (proj1 M) D S Q D0 D1 Linv Inv Bound L Top Apart Qd Qs Acc High Run)
as (v & Value & Lu & Tu & Hu & Cases & _).
rewrite Fixed in Tu,Cases;destruct Cases as [[Z _]|[_ ->]];[contradiction|].
exists 1;split;[lia|split;[exact(division_stay st u dst src qb n lead inverse Ctx Run Lu)|split;[right;exists d,top;repeat first [assumption|right;split;[reflexivity|assumption]|split]|exact Again]]].
+ exfalso;apply Ok;assert(U:u=set_clock(clock u) st) by(specialize(Same Empty);rewrite Same at 1;destruct st;reflexivity).
assert(Sm:clock u<clock st) by(pose proof(evaluate_clock _ _ _ _ Run) as H;cbn [dec_clock set_clock clock] in H;lia).
apply(clock_cycle (While division_guard division_iteration) st (clock u) r t Sm Loop);rewrite <-U;exact Again.
Qed.

Definition full_division_price:=option_map (fun b=>let g:=statement_steps(While division_guard division_iteration) in g+(g+b)*15) bounded_body_quote.
Theorem full_division_price_sound {F} (s:state 64 F) dst src qb n lead inverse fuel price:
full_division_price=Some price ->n<13 ->fq_inv_result lead inverse ->array_disjoint dst src ->array_disjoint qb dst ->array_disjoint qb src ->
full_context s dst src qb n lead inverse ->division_index s dst fuel ->
Qzd2.work_at s (While division_guard division_iteration) price.
Proof.
unfold full_division_price;destruct bounded_body_quote as [b|] eqn:B;[|discriminate];intros [= <-] Cap.
apply full_division_budget;[intros st M D;exact(bounded_division_body st n b B Cap M D)|exact Cap].
Qed.
Example reflected_full_division:full_division_price=Some 913789.
Proof. vm_compute;reflexivity. Qed.
End Qz4a5.

Module Qz4a6.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qz1d4 Qz13d Qz14a Qz1d2 Qz13c Qz13b Qz12e Qz133 Qz108 Qz149 Qzce Qzbe Qz7d Qzc Qz7b Qzd4 Qzd2 Qz1.
Open Scope N_scope.
Import Qz49c Qz4a5 Qz1d5 Qz14d Qz1d0 Qz1cf.
Definition rotation_updates:=match rotate_after_division with panLang.Seq _ p=>p|_=>panLang.Skip end.
Definition full_rotation_price:=match literal_scan_site temporary_copy,counted_quote(normal_lookup scalar_table) 2 rotation_updates with
|Some a,Some b=>Some(1+(a+b))|_,_=>None end.
Example reflected_full_rotation:full_rotation_price=Some 42786813772655.
Proof. vm_compute;reflexivity. Qed.
Lemma full_rotation_work {F} price: full_rotation_price=Some price ->@fine_budget F statement_steps rotate_after_division price.
Proof.
unfold full_rotation_price;destruct(literal_scan_site temporary_copy) as [a|] eqn:A;[|discriminate].
destruct(counted_quote(normal_lookup scalar_table) 2 rotation_updates) as [b|] eqn:B;[|discriminate].
intros [= <-] s r t k M.
exact(sequence_work_at temporary_copy rotation_updates a b s M
(fun res u h=>literal_scan_site_sound temporary_copy a A s res u h M)
(@counted_quote_sound F (normal_lookup scalar_table) 2 scalar_table_sound rotation_updates b B) r t k).
Qed.
Theorem full_reduce_rotate_work {F} (s:state 64 F) a b qb n lead inv v:
n<13 ->fq_inv_result lead inv ->array_disjoint a b ->array_disjoint qb a ->array_disjoint qb b ->
full_context s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->degree_certificate s a 13 v ->
work_at s reduce_then_rotate 42786814686445.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(division_start_index s a v Slot Cert) as [fuel Index].
apply(sequence_work_at (panLang.While division_guard division_iteration) rotate_after_division 913789 42786813772655 s (proj1 Ctx)).
- exact(full_division_price_sound s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@full_rotation_work F _ reflected_full_rotation).
Qed.
End Qz4a6.

Module Qz4a7.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz248 Qz7d.
Import Qz49f Qz49e Qz4a6 Qz49d Qz49c Qz330.
Lemma full_rotation_degree {F} (s t:state 64 F) n:full_rotation_inputs s n ->
evaluate(reduce_then_rotate,s)=(None,t) ->divisor_rank t<=n.
Proof.
intros (a & b & qb & x & y & tmp & lead & inv & v & N & Inv & AB & QA & QB & C & D & V & X & Y & T & Rt & Ra & Sep) E.
destruct(Qz1b.seq_done _ _ _ _ E) as (u & Div & Rot).
destruct(full_division_exit _ _ _ _ _ _ _ _ _ N Inv AB QA QB C D V Div)
as ((M & A & B & _) & val & _ & Rem).
assert(P:has_word u (strlit "s0") x /\has_word u (strlit "s1") y /\has_word u (strlit "tmp") tmp).
{ unfold has_word;repeat split;match goal with |-FLOOKUP _ ?key=_ =>rewrite(framed_sound key (While division_guard division_iteration) eq_refl _ _ _ Div Logic.I);assumption end. }
destruct P as (Xu & Yu & Tu).
destruct(euclid_rotation_result u t a b x y tmp (proj1 M) A B Xu Yu Tu Rt Rot)
as (_ & Next & _ & _ & _ & Cells).
unfold divisor_rank;rewrite Next;change(polynomial_rank t a<=n).
rewrite(rank_stable u t a (Cells a Ra Sep));exact(certified_remainder_rank _ _ _ _ Rem).
Qed.
Theorem full_array_pass_decreases {F} (s t:state 64 F) r:
mapped s ->full_pass_arrays s ->evaluate(euclid_pass,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) ->divisor_rank t<divisor_rank s.
Proof.
intros M Arrays E [->| ->];[|exfalso;exact(pass_cont_free _ _ _ E)].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) E) as (u & last & Path & _ & Rot & End).
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
pose proof(full_rotation_degree _ _ _ Inputs Rot) as Bound.
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & N & _ & _ & _ & _ & (_ & _ & _ & _ & D1 & _) & _).
destruct Arrays as (a0 & b0 & qb0 & x0 & y0 & tmp0 & _ & B & _ & _ & _ & _ & _ & Acc & _).
pose proof(scanned_pass_degree s u b0 n (proj1 M) B Acc N D1 Path);lia.
Qed.
Import Qz32f Qz1d5.
Local Opaque euclid_pass reduce_then_rotate normal_lookup scalar_table source_work evaluate.
Lemma full_array_pass_work {F} (s t:state 64 F) r k:mapped s ->full_pass_arrays s ->
evaluate(euclid_pass,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps euclid_pass s=Some k ->k<=pass_cost.
Proof.
intros M Arrays E Good W.
pose proof(@normal_quote_sound F _ scalar_table_sound _ _ reflected_prefix) as Prefix.
destruct(cut_or_visit _ _ _ _ inverse_normal_tail s) as [[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M (eq_trans BE E) Good (eq_trans BW W));unfold pass_cost,prefix_cost in *;lia.
- destruct(path_result _ _ _ _ _ Path _ _ E) as (last & Run).
destruct(source_work_total statement_steps reduce_then_rotate u) as (j & J).
destruct(prefix_work_split _ _ _ _ _ Path _ _ W J) as (z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate) PW) as Paid.
destruct(full_pass_rotation _ _ M Arrays Path) as (n & Inputs).
destruct Inputs as (a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(full_reduce_rotate_work u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J) as Suffix.
unfold pass_cost,prefix_cost in *;lia.
Qed.
Import Qz300.
End Qz4a7.

Module Qz4a8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz2ff Qz332 Qz49f Qz4a7.
Record full_workspace {F} (s:state 64 F) (a b qb x y tmp:word 64):Prop:={
workspace_r0:has_word s (strlit "r0") a;workspace_r1:has_word s (strlit "r1") b;
workspace_q:has_word s (strlit "q") qb;workspace_s0:has_word s (strlit "s0") x;
workspace_s1:has_word s (strlit "s1") y;workspace_tmp:has_word s (strlit "tmp") tmp;
workspace_a_read:accessible_coefficients s a;workspace_b_read:accessible_coefficients s b;
workspace_q_aligned:aligned 3 qb;workspace_q_limit:w2n qb+416<=dimword 64;
workspace_a_limit:w2n a+416<dimword 64;workspace_b_limit:w2n b+416<dimword 64;
workspace_q_a:separated_ranges qb a;workspace_q_b:separated_ranges qb b;workspace_a_b:separated_ranges a b;
workspace_s0_layout:inverse_scratch a b x;workspace_s1_layout:inverse_scratch a b y;workspace_tmp_layout:inverse_scratch a b tmp}.
Definition installed_full_workspace {F} (s:state 64 F):=exists a b qb x y tmp,full_workspace s a b qb x y tmp.
Lemma full_workspace_arrays {F} (s:state 64 F):installed_full_workspace s -> full_pass_arrays s.
Proof.
intros (a & b & qb & x & y & tmp & [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy [Tr [Sa Sb]]]).
exists a,b,qb,x,y,tmp;repeat first[assumption|split].
Qed.
Local Opaque euclid_pass reduce_then_rotate evaluate guest_table.
Lemma full_rotated_operands {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->has_word s (strlit "r0") a ->has_word s (strlit "r1") b ->
has_word s (strlit "q") qb ->has_word s (strlit "s0") x ->has_word s (strlit "s1") y ->has_word s (strlit "tmp") tmp ->
w2n tmp+416<dimword 64 -> evaluate(reduce_then_rotate,s)=(None,t) ->
has_word t (strlit "r0") b /\has_word t (strlit "r1") a /\has_word t (strlit "q") qb /\
has_word t (strlit "s0") y /\has_word t (strlit "s1") tmp /\has_word t (strlit "tmp") x.
Proof.
intros Map A B Q X Y T Tr Run;destruct(Qz1b.seq_done _ _ _ _ Run) as (mid & Div & Rot).
assert(Keep:forall key,framed key (While division_guard division_iteration)=true ->FLOOKUP(locals mid)key=FLOOKUP(locals s)key)
by(intros;apply(framed_sound _ _ H _ _ _ Div Logic.I)).
assert(Keys:has_word mid (strlit "r0") a /\has_word mid(strlit "r1") b /\has_word mid(strlit "s0") x /\has_word mid(strlit "s1") y /\has_word mid(strlit "tmp") tmp)
by(unfold has_word;repeat split;rewrite Keep by reflexivity;assumption).
destruct Keys as (Am & Bm & Xm & Ym & Tm).
destruct(euclid_rotation_result mid t a b x y tmp (eq_trans(evaluate_code_invariant _ _ _ _ Div)(proj1 Map)) Am Bm Xm Ym Tm Tr Rot) as (At & Bt & Xt & Yt & Tt & _).
assert(Qt:has_word t (strlit "q") qb) by(unfold has_word;rewrite(framed_sound (strlit "q") reduce_then_rotate eq_refl _ _ _ Run Logic.I);exact Q).
auto 8.
Qed.
Theorem full_workspace_after_pass {F} (s t:state 64 F) a b qb x y tmp:
mapped s ->full_workspace s a b qb x y tmp ->evaluate(euclid_pass,s)=(None,t) ->
full_workspace t b a qb y tmp x.
Proof.
intros M Workspace Run.
destruct Workspace as [A B Q X Y T Aa Ab Al Rq Ar Br Qa Qb AB Sx Sy St].
destruct(pass_rotation_run _ _ _ _ (reached_root euclid_pass s) Run) as (u & last & Path & Here & Rot & _).
assert(Registers:forall key,In key workspace_keys ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key /\FLOOKUP(locals t)key=FLOOKUP(locals last)key /\memory t=memory last)
by (intros key In;exact(pass_registers s t u last key In Path Run Rot)).
assert(Enter:forall key w,In key workspace_keys ->has_word s key w ->has_word u key w)
by (intros key w In;unfold has_word;rewrite(proj1(Registers key In));trivial).
assert(Exit:forall key w,In key workspace_keys ->has_word last key w ->has_word t key w)
by (intros key w In;unfold has_word;rewrite(proj1(proj2(Registers key In)));trivial).
Ltac workspace_key := cbn [workspace_keys List.map In];auto 7.
destruct(full_rotated_operands u last a b qb x y tmp (path_mapped _ _ _ _ M Here)
(Enter (strlit "r0") _ ltac:(workspace_key) A) (Enter (strlit "r1") _ ltac:(workspace_key) B) (Enter (strlit "q") _ ltac:(workspace_key) Q)
(Enter (strlit "s0") _ ltac:(workspace_key) X) (Enter (strlit "s1") _ ltac:(workspace_key) Y) (Enter (strlit "tmp") _ ltac:(workspace_key) T) (proj1 St) Rot)
as (At & Bt & Qt & Xt & Yt & Tt).
pose proof(proj2(proj2(Registers (strlit "r0") ltac:(workspace_key)))) as Mem.
assert(Cells:forall base,stable_coefficients last t base) by (intros base j k J K;unfold coefficient_cell;rewrite Mem;reflexivity).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
constructor;try assumption;try solve[eapply Exit;[workspace_key|assumption]].
- unfold accessible_coefficients;rewrite Dom;exact Ab.
- unfold accessible_coefficients;rewrite Dom;exact Aa.
- unfold separated_ranges in *;tauto.
- apply scratch_swapped;exact Sy.
- apply scratch_swapped;exact St.
- apply scratch_swapped;exact Sx.
Qed.
End Qz4a8.

Module Qz4a9.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz138 Qz329 Qz64 Qz122 Qz80 Qzdd Qz108 Qz4c.
Local Opaque evaluate.
Import Qz29b Qz32a Qz328 Qz333 Qz29a Qz335 Qz336 Qz8c Qz46 Qza8.
Import alignment.
Import Qz337 Qz14f Qza4.
Import Qz333 Qz32c Qz4d.
Local Opaque inverse_driver.
Lemma initialization_step {F} (target:prog 64) (s u:state 64 F) a b :inverse_driver_mark (Seq a b)=false ->
caller_path inverse_driver_mark target u (Seq a b) s ->
exists t,evaluate(a,s)=(None,t) /\ caller_path inverse_driver_mark target u b t.
Proof. intros Off P;inversion P;subst;try congruence;eauto. Qed.
End Qz4a9.

Module Qz4aa.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz3c Qz60 Qz13b Qz122 Qz139 Qz13a Qz13c Qz13d.
Open Scope N_scope.
Import Ast.
Import Qz1cd Qz7e Qz14a Qz1d4 Qz149 Qzce Qzbe.
Import Qz1d6 Qz1cf Qz7b Qz10 Qzc Qz17.
Import Qz191 Qz3c Qz2fa.
Import extra.
Import Qz2fb Qz3e Qzba Qzbd.
Import Qz2fc Qz1d3 Qz14a Qz1cf Qz1d4 Qz138 Qz12e Qz108 Qz105 Qz133.
Import Qz301 Qz123 Qz52 Qz3d Qz12a Qz12f Qze2 Qz12d Qze4 Qz102 Qz64 Qz132.
Import lemmas.
Import Qz32b Qz32c.
Import Qz32d.
Import alignment.
Import Qz32e Qz330 Qz32d.
Import Qz331.
Import alignment.
Import Qz332 Qz32f Qz248 Qz300 Qz7d Qz11.
Import Qz4a8 Qz49f Qz4a7 Qz335 Qz333 Qz336 Qz329 Qz328 Qz5f Qz334.
Import Parameters SourceSemantics.

Import alignment.
Import Qz12 Qz4a9 Qz32a Qz122 Qz4d.
Lemma ordinary_aligned_cell hp:ordinaryDomain hp ->aligned 3 hp=true.
Proof.
intro Dom;apply pan_globalsProof.in_addresses in Dom as (i & E & B).
change (i<3888119741) in B;change(hp=(n2w sourceBase+n2w i*n2w 8)%w) in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(((2701131776+i*8) mod 18446744073709551616) mod 8=0).
rewrite (N.mod_small (2701131776+i*8) 18446744073709551616) by lia;rewrite N.Div0.mod_add;reflexivity.
Qed.
Lemma first_modulus_access {F} (s t:state 64 F) hp a b c d:
mapped s ->has_word s (strlit "r0") hp ->evaluate(modulus_store 0 a b c d,s)=(None,t) ->ordinaryDomain hp.
Proof.
intros M Ptr Run;unfold modulus_store in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
change(eval s (modulus_address 0)) with (FLOOKUP(locals s)(strlit "r0")) in Run;rewrite Ptr in Run.
change(eval s (modulus_rhs a b c d)) with (Some(quad(n2w a)(n2w b)(n2w c)(n2w d))) in Run.
cbn [ValWord] in Run;destruct(mem_stores hp _ _ _) as [m|] eqn:Stores in Run;[|discriminate Run].
change(mem_stores hp [panSem.Word(n2w a);panSem.Word(n2w b);panSem.Word(n2w c);panSem.Word(n2w d)] (memaddrs s)(memory s)=Some m) in Stores.
cbn [mem_stores] in Stores;unfold mem_store at 1 in Stores;destruct(classical_dec _) as [Dom|Miss];[rewrite <-(proj2 M);exact Dom|discriminate Stores].
Qed.
Theorem initialized_base_access {F} (s u:state 64 F) hp:
mapped s ->has_word s(strlit "r0")hp ->
caller_path inverse_driver_mark inverse_driver u initialized_body s ->ordinaryDomain hp.
Proof.
intros M Hp P;rewrite actual_modulus_setup in P.
destruct(initialization_step _ _ _ first_clear _ eq_refl P) as (st & Clear & Path).
destruct(initialization_step _ _ _ (modulus_store 0 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255) _ eq_refl Path) as (mid & Store & _).
apply(first_modulus_access st mid hp 5544790254283102953 13698472384431417117 4628036095437277618 2762764518496934255 (mapped_preserved _ _ _ _ Clear M));[|exact Store].
unfold has_word;rewrite(framed_sound (strlit "r0") first_clear eq_refl _ _ _ Clear Logic.I);exact Hp.
Qed.
End Qz4aa.

Module Qz4ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qz3 Qz1 Qze5 Qz4c Qz4d Qz19f Qz63 Qz3c Qz17 Qz3e Qz46.
Open Scope N_scope.
Definition writes_slot key off (p:prog 64):=match p with
|Store a (Const _)=>bool_decide(fixed_offset key a=Some off)|_=>false end.
Fixpoint constructor_writes key off (p:prog 64):=match p with
|Seq a b=>frame_statement a && (writes_slot key off a || (framed key a && constructor_writes key off b))
|DecCall name _ _ _ b=>negb(bool_decide(name=key)) && constructor_writes key off b
|_=>false end.
Local Opaque evaluate.
Lemma constructor_writes_sound {F} key off p:constructor_writes key off p=true ->
forall(s t:state 64 F) base ret,mapped s ->has_word s key base ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ordinaryDomain(base+n2w off)%w.
Proof.
induction p;cbn [constructor_writes];try discriminate;intros H st t base ret M B Run.
- apply andb_true_iff in H as(A & H).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as[[r|]u] eqn:Left.
{ injection Run as -> ->;exfalso;exact(frame_statement_exit _ A _ _ _ Left). }
apply orb_true_iff in H as[Hit|Next].
+ destruct p1;try discriminate Hit;match type of Left with evaluate(Store _ ?v,_)=_=>destruct v;try discriminate Hit end.
apply bool_decide_spec in Hit;rewrite <-(proj2 M).
exact(proj1(stored_word st u e (Const w) _ w (fixed_address _ _ _ _ _ Hit B) eq_refl Left)).
+ apply andb_true_iff in Next as(Fr & Next);apply(IHp2 Next u t base ret (mapped_preserved _ _ _ _ Left M));[|exact Run].
unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ Left Logic.I);exact B.
- apply andb_true_iff in H as(Diff & H);apply Bool.negb_true_iff in Diff .
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & val & z & last & _ & _ & Call & Tail & _).
lazymatch type of Tail with evaluate(_,?en)=_=>apply(IHp H en last base ret (mapped_preserved _ _ _ _ Call M));[|exact Tail] end.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true) by(apply bool_decide_spec;reflexivity);congruence end|exact B].
Qed.
Example constructor_required_stores:constructor_writes (strlit "e") 40 frame_constructor_tail=true /\
constructor_writes (strlit "e") 216 frame_constructor_tail=true.
Proof. split;reflexivity. Qed.
Import lemmas.
Import alignment.

Import Parameters.
Import Qz12 Qz4aa Qze5 Qzdb.
Definition handler_frame_cells (ev:word 64):=w2n ev+280<=dimword 64 /\
forall i,40<=i<=216 -> i mod 8=0 ->ordinaryDomain(ev+n2w i)%w.
Lemma constructor_cells ev:ordinaryDomain(ev+n2w 40)%w ->ordinaryDomain(ev+n2w 216)%w ->handler_frame_cells ev.
Proof.
intros First Last;destruct(ordinary_cell _ First) as(Low & _);destruct(ordinary_cell _ Last) as(_ & High).
assert(Room:w2n ev+280<=dimword 64).
{ destruct(ordinary_cell _ First) as(L & H);unfold word_add in L,H;rewrite !w2n_n2w in L,H.
change(sourceBase) with 2701131776 in L;change(heapEnd) with 33806089704 in H.
change(dimword 64) with 18446744073709551616 in *;change(40 mod 18446744073709551616) with 40 in L,H.
pose proof(w2n_lt ev) as Bound;change(dimword 64) with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n ev+40)18446744073709551616);[rewrite N.mod_small in H by lia;lia|].
replace(w2n ev+40) with ((w2n ev+40-18446744073709551616)+1*18446744073709551616) in L by lia.
rewrite N.Div0.mod_add,N.mod_small in L by lia;lia. }
assert(A:forall i,i<=216 -> w2n(ev+n2w i)%w=w2n ev+i) by(intros;apply frame_slot_offset;lia).
pose proof(ordinary_aligned_cell _ First) as Al;apply aligned_iff in Al;change(w2n(ev+n2w 40)%w mod 8=0) in Al.
rewrite A in Al,Low,High by lia;change(2701131776<=w2n ev+40) in Low;change(w2n ev+216+8<=33806089704) in High.
split;[exact Room|intros i I M];unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n ev+i-sourceBase)/8);split.
- change((ev+n2w i)%w=(n2w sourceBase+n2w((w2n ev+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(ev+n2w i)%w) at 1;rewrite A by lia;f_equal;unfold sourceBase;lia.
- change((w2n ev+i-2701131776)/8<3888119741);lia.
Qed.
End Qz4ab.

Module Qz4ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz17 Qz72 Qz356 Qz4a Qz5f Qz2f9 Qz2aa Qze5 Qz1.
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
Import Qz63 Qz3c Qz4ab.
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
End Qz4ac.

Module Qz4ad.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qz4ab Qz2b4 Qz4ac Qz2b2.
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
End Qz4ad.

Module Qz4ae.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Lemma singleton_root_frame {F}(s t:state 64 F) ev rec:memory_globals t=memory_globals s ->singleton_root s ev rec ->singleton_root t ev rec.
Proof. intros Eq R;apply single_root_credit;apply(root_credit_frame s t ev rec word_root_cap Eq),single_root_credit,R. Qed.
End Qz4ae.

Module Qz4af.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz1a6 Qz46d Qz46e Qz4c Qz48e Qz48f Qz196 Qz2cb.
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
Qz7e.entry_call s f xs p ls rt ->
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
End Qz4af.

Module Qz4b0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Open Scope N_scope.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz479 Qzda.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 ProtectedGlobal Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz51 Qz2e3 Qz2c2.
Import Qz2da Qz1c0 Qz2d5 Qz2d8.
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
End Qz4b0.

Module Qz4b1.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz1a6 Qz46d Qz46e Qz4c Qz48e Qz48f Qz196 Qz2cb.
Import list.
Import Qz4af Qz48a Qz48d Qz48b Qz2d8 Qz4b0 Qz18a Qze5 Qz4d Qz4c Qz1a6.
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
End Qz4b1.

Module Qz4b2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz461 Qz460 Qz51 Qz7e Qz19d Qz31f Qz5 Qz3.
Import Qz466 Qz465 Qz387.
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
End Qz4b2.

Module Qz4b3.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz466 Qz2f4 Qz2f5 Qz352 Qz2b8 Qz51 Qz52 Qz4b2 Qz464.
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
End Qz4b3.

Module Qz4b4.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz1a6 Qz46d Qz46e Qz4c Qz48e Qz48f Qz196 Qz2cb.
Import list.
Import Qz4b3 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f.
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
End Qz4b4.

Module Qz4b5.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz466 Qz2f4 Qz2f5 Qz352 Qz2b8 Qz51 Qz52 Qz4b2 Qz464.
Import words.
Import asm.
Import panLang.
Import Qz38f Qz7f.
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
End Qz4b5.

Module Qz4b6.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd7 Qz8c.
Local Opaque evaluate.
Import Qz60 Qz3c Qz3d Qz64 Qz11d.
Import Qz1b9 Qzd8 Qzba.
Import Qzfd.
Import Qz46 Qz4c Qz7f Qz4d Qz63 Qz51 Qz52.
Import Qz131 Qz1ba Qz2a9 Qz2ac Qz17 Qze5.
Import Parameters.
Theorem completed_jump_scan {F}(s t:state 64 F) pc len r:
mapped s ->has_word s(strlit "pc")pc ->has_word s(strlit "n")len ->
evaluate(jd_loop,s)=(r,t) ->
(r=None ->w2n len<=w2n pc+33*jd_rank s) /\(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc t r;remember(clock s) as k eqn:K;revert s K.
induction k as[k IH] using(well_founded_induction N.lt_wf_0).
intros s -> pc t r M P N Run.
change(evaluate(While jd_test jd_body,s)=(r,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s jd_test) as[[[flag]| | ]|] eqn:G;try solve[injection Run as <- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0)) eqn:Z;cbn [negb] in Run.
{ injection Run as <- <-;split;[intros _|discriminate].
apply bool_decide_spec in Z;subst flag;cbn [jd_test eval] in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(n2w 0))) in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0) eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(jd_body,dec_clock s)) as[[exit|] u] eqn:Step.
{ pose proof(falls_through_sound jd_body eq_refl _ _ _ Step) as Fall;destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
destruct(jd_pc_delta (dec_clock s) u pc P Step) as(d & Width & Next).
pose proof(counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N) as Nu;rewrite Step,(proj1 WORD_ADD_0) in Nu.
assert(Lt:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ Step) as C;cbn [clock dec_clock set_clock] in C;lia).
destruct(IH _ Lt u eq_refl (pc+d)%w t r (mapped_preserved _ _ _ _ Step M) Next Nu Run) as(Done & NoReturn).
split;[intro Success|exact NoReturn];specialize(Done Success).
pose proof(jd_advance (dec_clock s) u M Step) as Drop;change(jd_rank(dec_clock s)) with (jd_rank s) in Drop.
unfold word_add in Done;rewrite w2n_n2w in Done;pose proof(N.Div0.mod_le (w2n pc+w2n d)(dimword 64));lia.
Qed.
Import Qz2ab Qz49 Qz63 Qza8.
Theorem returned_jumpdest_length {F}(s t:state 64 F) len ret:
mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len<=33*(heapEnd-sourceBase).
Proof.
intros M Len E;rewrite compute_jumpdests_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & rv & u & last & Args & Look & Alloc & Body & End).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Me:mapped entry) by exact(mapped_preserved _ _ _ _ Alloc M).
assert(Le:has_word entry(strlit "n")len) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(call_then_return _ _ _ _ _ _ Body) as(vs2 & p & local & sh & val & z & A & L & Clear & Scan).
destruct(returned_decl _ _ _ _ _ _ _ Scan) as(init & v & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(P:has_word st0(strlit "pc")(n2w 0) /\has_word st0(strlit "n")len) by(unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(M0:mapped st0) by exact(mapped_preserved _ _ _ _ Clear Me).
change(evaluate(Seq jd_loop bitmap_finish,st0)=(Some(panSem.Return ret),v)) in Loop.
rewrite evaluate_eqn in Loop;cbn [evaluate_body] in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(jd_loop,st0)) as[r mid] eqn:ScanLoop.
destruct(completed_jump_scan st0 mid (n2w 0) len r M0 (proj1 P)(proj2 P) ScanLoop) as(Bound & NoReturn).
destruct r as[out|];[injection Loop as -> ->;exfalso;apply(NoReturn ret);reflexivity|].
specialize(Bound eq_refl);change(w2n len<=33*jd_rank st0) in Bound.
eapply N.le_trans;[exact Bound|apply N.mul_le_mono_l].
unfold jd_rank;destruct(eval st0 jd_addr) as[[[addr]| | ]|];try apply N.le_0_l;apply N.sub_le_mono_l,N.le_max_l.
Qed.
Corollary returned_jumpdest_length_fits {F}(s t:state 64 F) len ret:
mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
w2n len+63<dimword 64.
Proof.
intros M L E;pose proof(returned_jumpdest_length s t len ret M L E) as Bound.
let bound:=eval vm_compute in (33*(heapEnd-sourceBase)) in change (w2n len<=bound) in Bound.
change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qz4b6.

Module Qz4b7.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2ac Qz2a9 Qz2ab.
Import Qz4b6 Qz17 Qz2ad Qz2b3 Qz2b4 Qz2a6 Qz2b0 Qz2cd.
Lemma returned_bitmap_header_length {F}(s t:state 64 F) msg len ret:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 120=panSem.Word len ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Sr Len E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
exact(returned_jumpdest_length_fits entry z len rv Map eq_refl Call).
Qed.
Theorem returned_frame_new_length {F}(s t:state 64 F) msg fp sp len ret:
mapped s ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len E.
destruct(gas_cell s msg 40) as[gas] eqn:G;destruct(gas_cell s msg 48) as[bank] eqn:B.
destruct (frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert (Lu:gas_cell u msg 120=panSem.Word len).
{ unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len. }
exact(returned_bitmap_header_length u last msg len ret (MapU Map) Mu Lu Run).
Qed.
Theorem returned_frame_open_length {F}(s t:state 64 F) ev msg fp sp len ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros Map Ev Msg Fp Sp Order Sep Room Len E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
exact(returned_frame_new_length entry u msg fp sp len val Map eq_refl Fp Sp Order Sep Room Len New).
Qed.
End Qz4b7.

Module Qz4b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3a3 Qz51 Qz63 Qz8c Qz19b Qz195.
Import extra.
Import option.
Import Qz58 Qz3a4 Qz2a3 Qz191 Qz321 Qz19b Qz7e Qz1a2 Qzc Qz10 Qz11 Qz248 Qz8f Qzca Qz1a3 Qz17.
Import Qz3e Qze6 Qz3a5 Qz49 Qz63 Qz4b Qze5 Qz5f Qz46.
Import Parameters.
Fixpoint returns_local (key:mlstring) (p:prog 64):bool:=match p with
|panLang.Return(Var Local k)=>bool_decide(k=key)
|Dec k _ _ b|DecCall k _ _ _ b=>bool_decide(k<>key)&&returns_local key b
|Seq p q=>framed key p &&returns_local key p &&returns_local key q
|If _ a b=>returns_local key a && returns_local key b
|_=>all_returns(fun _=>false)p end.
Lemma returns_local_sound {F} key p:returns_local key p=true ->forall (s t:state 64 F) ret out,
has_word s key out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord out.
Proof.
induction p;cbn [returns_local];intro Q;intros st t ret out Ptr E;
try solve [exfalso;lazymatch type of E with evaluate(?p,_)=_=>exact(@all_returns_sound F (fun _=>false) (fun _=>False) ltac:(intros expr Impossible;discriminate Impossible) p Q st t ret E) end].
- apply Bool.andb_true_iff in Q as (D & B);apply bool_decide_spec in D.
destruct(returned_decl _ _ _ _ _ _ _ E) as (x & u & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- apply Bool.andb_true_iff in Q as (A & B);apply Bool.andb_true_iff in A as (K & A).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[r|] u] eqn:Part;[injection E as -> ->;eapply(IHp1 A);eassumption|].
eapply(IHp2 B);[|exact E];unfold has_word;rewrite(framed_sound key p1 K st u None Part Logic.I);exact Ptr.
- apply Bool.andb_true_iff in Q as (A & B);rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| |]|];try discriminate E;destruct(negb _) in E;[eapply(IHp1 A)|eapply(IHp2 B)];eassumption.
- apply Bool.andb_true_iff in Q as (D & B);apply bool_decide_spec in D.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & x & z & u & _ & _ & _ & Tail & _);eapply(IHp B);[|exact Tail].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact Ptr.
- destruct e;try discriminate Q;destruct v;try discriminate Q;apply bool_decide_spec in Q;subst.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Ptr in E;destruct(_<=?_) in E;[injection E as <- _;reflexivity|discriminate E].
Qed.

Definition allocated_result_body:=match message_wrapper with Seq _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example wrapper_allocation:message_wrapper=Seq panLang.Skip (DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] allocated_result_body) /\
returns_local(strlit "out") allocated_result_body=true.
Proof. vm_compute;auto. Qed.
Theorem message_buffer_allocated {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(message_wrapper,s)=(Some(panSem.Return ret),t) ->
exists out,ret=ValWord out /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord out) /\
(w2n out<=scratchStart ->w2n out+96<=scratchStart).
Proof.
intros C Run;rewrite(proj1 wrapper_allocation) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & value & mid & u & Args & Look & Call & Tail & _).
change(Some [ValWord(n2w 96:word 64)]=Some vs) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry (strlit "n")(n2w 96)) by reflexivity.
destruct(heap_alloc_return entry mid (n2w 96) value C N Call) as (out & Heap & Room & Hi & -> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>assert(Ptr:has_word st (strlit "out")out) by (unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
pose proof(returns_local_sound _ _ (proj2 wrapper_allocation) _ _ _ out Ptr Tail) as Ret.
exists out;split;[exact Ret|split;[exact Heap|intro Low]].
specialize(Room Low);change(w2n out+96<=w2n(heap_next out(n2w 96))) in Room;exact(N.le_trans _ _ _ Room Hi).
Qed.
End Qz4b8.

Module Qz4b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3a3 Qz51 Qz63 Qz8c Qz19b Qz195.
Import extra.
Import option.
Import Qz58 Qz3a4 Qz2a3 Qz191 Qz321 Qz19b Qz7e Qz1a2 Qzc Qz10 Qz11 Qz248 Qz8f Qzca Qz1a3 Qz17.
Import Qz3e Qze6 Qz3a5 Qz49 Qz63 Qz4b Qze5 Qz5f Qz46.
Import Parameters.
Import Qz4b8.
Definition keeps_return {F} key (p:prog 64):=forall (s t:state 64 F) r w,has_word s key w ->
evaluate(p,s)=(r,t) ->match r with None=>has_word t key w|Some(panSem.Return v)=>v=ValWord w|_=>True end.

Lemma catch_keeps_return {F} key tag name h f args:key<>name ->@keeps_return F key h ->
@keeps_return F key (Call(Some(None,Some(tag,(name,h))))f args).
Proof.
intros D IH s t r w P E;destruct r as [res|];[destruct res;try exact Logic.I|].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:destruct(extra.OPT_MMAP _ _);[|discriminate E].
all:destruct(lookup_code _ _ _) as [[pc [ls sh]]|];[|discriminate E].
all:destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
all:destruct(evaluate(pc,_)) as [[out|] z] eqn:B;[destruct out|];try discriminate E.
all:try solve[destruct(negb _) in E;try discriminate E;injection E as <-;exact P].
all:destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
all:lazymatch type of E with evaluate(_,?st)=(?r,_)=>apply(IH st t r w);[|exact E] end;
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact P.
Qed.
Fixpoint checked_return depth key (p:prog 64):bool:=
if returns_local key p && framed key p then true else
match depth with O=>false|S d=>match p with
|Seq a b|If _ a b=>checked_return d key a && checked_return d key b
|Dec k _ _ q|DecCall k _ _ _ q=>bool_decide(key<>k)&&checked_return d key q
|Call(Some(None,Some(_,(k,q)))) _ _=>bool_decide(key<>k)&&checked_return d key q
|_=>false end end.
Lemma checked_return_sound {F} depth key p:checked_return depth key p=true ->@keeps_return F key p.
Proof.
revert p;induction depth as [|d IH];intros p;cbn [checked_return];destruct(returns_local key p && framed key p)%bool eqn:Fast.
1,3:intros _ st t r w P Run;apply Bool.andb_true_iff in Fast as (A & B);destruct r as [res|];[destruct res;try exact Logic.I;eapply returns_local_sound;eassumption|unfold has_word;rewrite(framed_sound _ _ B _ _ _ Run Logic.I);exact P].
- discriminate.
- destruct p;try discriminate.
+ intros Q;apply Bool.andb_true_iff in Q as (D & Q);apply bool_decide_spec in D.
intros st t r w P Run;destruct r as [res|];[destruct res;try exact Logic.I|].
* destruct(returned_decl _ _ _ _ _ _ _ Run) as (newval & u & _ & R & _);eapply(IH _ Q _ _ (Some(panSem.Return _)) w);[|exact R].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(normal_decl _ _ _ _ _ _ Run) as (newval & u & _ & R & ->);apply leave_word;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
+ intros Q;apply Bool.andb_true_iff in Q as (A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[o|] u] eqn:L;[injection Run as <- <-;exact(IH _ A _ _ _ _ P L)|exact(IH _ B _ _ _ _ (IH _ A _ _ None _ P L) Run)].
+ intros Q;apply Bool.andb_true_iff in Q as (A & B);intros st t r w P Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e) as [[[b]| |]|];try solve[injection Run as <- <-;exact Logic.I].
destruct(negb _);[exact(IH _ A _ _ _ _ P Run)|exact(IH _ B _ _ _ _ P Run)].
+ destruct o as [[[dst|][[tag [name h]]|]]|];try discriminate;intro Q;apply Bool.andb_true_iff in Q as (D & Q);apply catch_keeps_return;[apply bool_decide_spec in D;exact D|apply IH,Q].
+ intro Q;apply Bool.andb_true_iff in Q as (D & Q);apply bool_decide_spec in D;intros st t r w P Run.
destruct r as [res|];[destruct res;try exact Logic.I|].
* destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & _);eapply(IH _ Q _ _ (Some(panSem.Return _)) w);[|exact R].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
* destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & pc & ls & rt & newval & z & u & _ & _ & _ & R & ->);apply leave_word;[congruence|eapply(IH _ Q _ _ None w);[|exact R]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact P.
Qed.

Definition opened_child_tail:=match function_body guestFn_frame_open with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition process_child_tail:=match process_body with Seq _ (Seq _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ q))))=>q|_=>panLang.Skip end.
Example child_return_checks:checked_return 12 (strlit "child") opened_child_tail=true /\checked_return 12 (strlit "child") process_child_tail=true.
Proof. vm_compute;auto. Qed.
Definition frame_arena {F} (s:state 64 F):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
scratchStart<=w2n fp /\w2n fp<=w2n sp /\w2n sp<=scratchEnd.
Lemma open_returns_record {F} (s t:state 64 F) ret:
code s=guest_table ->frame_arena s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists frame,ret=ValWord frame /\frame_record frame.
Proof.
intros C (fp & sp & Fp & Sp & Low & Order & High) E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & z & _ & Bind & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ C D Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
destruct(frame_new_record en mid fp sp v C Fp Sp Low Order High Call) as (frame & -> & Record & _).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(checked_return_sound 12 (strlit "child") opened_child_tail
(proj1 child_return_checks) st u (Some(panSem.Return ret)) frame ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) end.
Qed.

Theorem process_returns_record {F} (s t:state 64 F) ret:code s=guest_table ->frame_arena s ->
evaluate(process_body,s)=(Some(panSem.Return ret),t) ->exists frame,ret=ValWord frame /\frame_record frame.
Proof.
intros C Arena E;cbv [process_body function_body guestFn_process_message body] in E;lazymatch type of E with evaluate(Seq ?p _,_) = _=>set(gate:=p) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(gate,s)) as [[r|] a] eqn:Guard.
{ injection E as -> ->;exfalso;exact(@all_returns_sound F (fun _=>false) (fun _=>False) ltac:(intros expr Bad;discriminate Bad) gate eq_refl s t ret Guard). }
unfold gate in Guard;rename E into Next.
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard.
lazymatch type of Guard with context[eval s ?g]=>destruct(eval s g) as [[[w]| |]|] eqn:Test;try discriminate Guard end.
destruct(negb _) in Guard.
{ rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;repeat match type of Guard with context [match ?x with _=>_ end]=>destruct x eqn:? in Guard end;discriminate Guard. }
rewrite(evaluate_eqn panLang.Skip) in Guard;injection Guard as <-.
rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Next.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (pv & z & _ & B & _).
destruct(returned_decl _ _ _ _ _ _ _ B) as (cv & z' & _ & Bind & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & rt & v & mid & u & _ & Look & Call & Tail & _).
assert(D:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by (vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(mapped_body st _ _ _ _ _ _ _ _ C D Look) as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
destruct(open_returns_record en mid v C Arena Call) as (frame & -> & Record).
exists frame;split;[|exact Record].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(checked_return_sound 12 (strlit "child") process_child_tail
(proj2 child_return_checks) st u (Some(panSem.Return ret)) frame ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) end.
Qed.
End Qz4b9.

Module Qz4ba.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Definition parent_cont_bind:=Dec(strlit "parent_cont") One (Var Global(strlit "cur_cont")) root_open.
Definition parent_bind:=Dec(strlit "parent") One (Var Global(strlit "ev")) parent_cont_bind.
Definition guarded_open:=Seq panLang.Skip parent_bind.
Definition depth_guard:=Cmp asm.Lower (Const(n2w 1024))(panLang.Load One(Op asm.Add [loc "msg";Const(n2w 128)])).
Definition depth_guard_command:=If depth_guard (Raise(strlit "EvmErr")(Const(n2w 7))) panLang.Skip.
Definition root_open_header(p:prog 64):=match p with DecCall _ _ f [_;Const w] _=>bool_decide(f=strlit "frame_open") &&bool_decide(w=n2w 0)|_=>false end.
Definition cont_header(p:prog 64):=match p with Dec _ _ _ b=>root_open_header b|_=>false end.
Definition parent_header(p:prog 64):=match p with Dec _ _ _ b=>cont_header b|_=>false end.
Definition guard_header(p:prog 64):=match p with Seq panLang.Skip b=>parent_header b|_=>false end.
Example root_parent_chain:
sole_parent root_open_header parent_cont_bind /\sole_parent cont_header parent_bind /\
sole_parent parent_header guarded_open /\sole_parent guard_header process_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque root_open.
Lemma depth_guard_state {F}(s t:state 64 F):evaluate(depth_guard_command,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [depth_guard_command evaluate_body];destruct(eval s depth_guard) as[[[w]| | ]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn [evaluate_body eval];intro E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v in E end;congruence.
Qed.
End Qz4ba.

Module Qz4bb.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz1a6 Qz46d Qz46e Qz4c Qz48e Qz48f Qz196 Qz2cb.
Import list.
Import Parameters.
Import Qz4b7 Qz2c7 Qz2ec Qz5f Qz1ad Qz1d Qz2f0 Qz4b9 Qze5.
Import Qz46c Qz46a Qz490 Qz2a3 Qz38f Qzc Qz10 Qz1a3.
Import Qz4ba.
Definition message_operand {F}(s:state 64 F) msg:=guest_arenas s /\w2n msg+176<=scratchStart /\cell_nat s msg 40<=200000000.
Lemma message_operand_frame {F}(s t:state 64 F) msg:memory_globals t=memory_globals s ->message_operand s msg ->message_operand t msg.
Proof.
intros Eq ((hp & fp & sp & Ptr & Ord) & Range & Gas);unfold memory_globals in Eq;injection Eq as Mem Globals.
split;[exists hp,fp,sp;split;[unfold arena_pointers;rewrite Globals;exact Ptr|exact Ord]|split;[exact Range|unfold cell_nat,gas_cell in *;rewrite Mem;exact Gas]].
Qed.
End Qz4bb.

Module Qz4bc.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz1a6 Qz46d Qz46e Qz4c Qz48e Qz48f Qz196 Qz2cb.
Import list.
Import Qz4b3 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f.
Import Qz38f Qz4b5 Qz4b1 Qz4b4 Qz465 Qz46a Qz4bb.
Lemma spill_reset_exact p:spill_reset p=true ->p=clear_root_spill.
Proof.
intro H;unfold spill_reset in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & I) & W).
apply bool_decide_spec in K,I,W;subst;reflexivity.
Qed.
















Local Opaque guest_table depth_prepare depth_helper_analysis.
End Qz4bc.

Module Qz4bd.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ad Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Definition save_state_usage:prog 64:=Store (gas_addr(strlit "ev")200)(Var Local(strlit "used")).
Definition save_reservoir:prog 64:=Store (increment(strlit "msg")(n2w 48))(gas_load(strlit "ev")72).
Import asm.
Import panLang.
Definition usage_store(p:prog 64):=match p with Store(Op Add [Var Global e;Const i])(Var Local used)=>
bool_decide(e=strlit "ev") &&bool_decide(i=n2w 200) &&bool_decide(used=strlit "used")|_=>false end.
Definition reservoir_store(p:prog 64):=match p with Store(Op Add [Var Local m;Const i])(panLang.Load One(Op Add [Var Global e;Const j]))=>
bool_decide(m=strlit "msg") &&bool_decide(i=n2w 48) &&bool_decide(e=strlit "ev") &&bool_decide(j=n2w 72)|_=>false end.
Definition direct_prepare p:=pure_statement p ||(usage_store p ||spill_reset p ||reservoir_store p).
Import Qz4bc.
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
End Qz4bd.

Module Qz4be.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Inductive lexical_edge:=seq_first|seq_second|conditional_yes|conditional_no|declaration_tail|binding_tail.
Definition descend (d:lexical_edge)(p:prog 64):option(prog 64):=match d,p with
|seq_first,Seq a _|seq_second,Seq _ a|conditional_yes,If _ a _|conditional_no,If _ _ a
|declaration_tail,Dec _ _ _ a|binding_tail,DecCall _ _ _ _ a=>Some a|_,_=>None end.
Fixpoint path_mark (ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):=match ds with
|[]=>mark p|d::rest=>match descend d p with Some q=>path_mark rest mark q|None=>false end end.
Fixpoint unique_route (ds:list lexical_edge)(mark:prog 64->bool)(p goal:prog 64):Prop:=match ds with
|[]=>p=goal /\mark goal=true
|d::rest=>match descend d p with Some q=>sole_parent (path_mark rest mark) p /\unique_route rest mark q goal|None=>False end end.
Fixpoint follows_route {F} (ds:list lexical_edge)(p:prog 64)(entry:state 64 F)(q:prog 64)(last:state 64 F):Prop:=match ds with
|[]=>p=q /\ entry=last
|d::rest=>exists b u,descend d p=Some b /\child_run p entry b u /\follows_route rest b u q last end.
Lemma unique_mark ds mark p goal:unique_route ds mark p goal ->path_mark ds mark p=true.
Proof.
revert p;induction ds as[|d rest IH];intros p H;cbn [unique_route path_mark] in *;[destruct H as[-> M];exact M|].
destruct(descend d p);[apply IH;exact(proj2 H)|contradiction].
Qed.
Theorem recover_route {F} ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->code start=guest_table ->reached Qz1d.entry_call start goal last ->
exists entry,reached Qz1d.entry_call start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route] in H;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as(Parents & Tail).
destruct(IH b Tail C R) as(u & At & Steps).
destruct(recover_sole_parent _ _ _ _ _ Parents C At (unique_mark _ _ _ _ Tail)) as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
End Qz4be.

Module Qz4bf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Import Qz4be Qz3e.
Fixpoint slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_route key rest b
|_,_=>false end.
Lemma installed_binding_edge {F} rest mark key sh f args b target (s u:state 64 F):
unique_route(binding_tail::rest)mark(DecCall key sh f args b)target ->code s=guest_table ->
child_run(DecCall key sh f args b)s b u ->
exists body ls rt val z,Qz7e.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
u=set_var key val(set_locals(locals s)z).
Proof.
intros (((Decl & _) & _) & Tail) C Edge;inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(marked_call_origin (path_mark rest mark) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Tail)) as Bad;discriminate Bad end.
- eauto 9.
Qed.
Lemma child_code {F} p(s:state 64 F)b u:code s=guest_table ->child_run p s b u ->code u=guest_table.
Proof. intros C Edge;exact(path_code p s C _ _ (reached_child p s p s b u(reached_root _ _)Edge)). Qed.
Local Opaque guest_table guestAst evaluate.
Lemma slot_update_unequal (key name:mlstring) (v0:panSem.v 64) tab:negb(bool_decide(key=name))=true ->FLOOKUP(tab |+ (name,v0))key=FLOOKUP tab key.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide(name=key));[subst;rewrite bool_decide_eq_true_2 by reflexivity;discriminate|reflexivity]. Qed.
Theorem lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;apply andb_true_iff in Frame as(Safe & Next);
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
End Qz4bf.

Module Qz4c0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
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
+ match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ Cu Safe More);congruence.
+ rewrite(IHp Ok _ _ _ Cu More Q);apply slot_update_unequal,D.
Qed.
End LocalReach.
End Qz4c0.

Module Qz4c1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qz5 Qz2f4 Qz38f.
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
End Qz4c1.

Module Qz4c2.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150 Qz2b3 Qz17 Qz2a6 Qz2a7.
Import Qz29a Qz2b0 Qza8 Qz4ac Qz2b4 Qz2b2 Qz72 Qz2f9 Qz2f8 Qz2aa Qz3ce.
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
End Qz4c2.

Module Qz4c3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz123 Qz51 Qz52 Qz19e Qz45 Qz19f Qz1 Qz3d Qz72.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz1a0.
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
End Qz4c3.

Module Qz4c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz123 Qz51 Qz52 Qz19e Qz45 Qz19f Qz1 Qz3d Qz72.
Open Scope N_scope.

Import lemmas.
Import extra.
Import Qz1a0.
Import panProps.
Import Qz3c3 Qz3e Qz196 Qz4c3 Qz17.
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
End Qz4c4.

Module Qz4c5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
Import Qz3c3 Qz1 Qz196.
Open Scope N_scope.
Import Qz4c4.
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
+ match goal with H:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allow closed _ _ _ _ _ _ C H Allowed) as Safe end.
exfalso;pose proof(excluded_reach mark allow closed _ _ _ _ (child_code _ _ _ _ C Step) Safe More);congruence.
+ eapply IHp;[exact Ok|eapply child_code;eassumption|eapply lexical_extend;[exact Keys|reflexivity || assumption]|exact More|exact W].
Qed.
End CheckedStores.
End Qz4c5.

Module Qz4c6.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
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

Import Qz4c5.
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
End Qz4c6.

Module Qz4c7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz7e Qz19d Qz3e Qz2f4 Qz431 Qz4bf.
Import Qz31f Qz2b7 Qz3.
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
called p f=true ->Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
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
End Qz4c7.

Module Qz4c8.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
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
End Qz4c8.

Module Qz4c9.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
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
Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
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

Import Qz4c8.
Definition dispatch_data_writer f:=existsb(fun g=>bool_decide(f=g))(List.map strlit
["compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Lemma dispatch_writer_classes f:dispatch_mutates f=true ->fee_entry f=true \/dispatch_data_writer f=true.
Proof.
unfold dispatch_mutates,fee_entry,dispatch_data_writer;cbn [List.map existsb].
repeat rewrite Bool.orb_true_iff;tauto.
Qed.
End Qz4c9.

Module Qz4ca.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29c Qz29b Qza6 Qz5f Qz3 Qz5 Qz17 Qz8c Qza8 Qz29a Qz1 Qzdb Qz7e Qz191 Qz1a2 Qz1c7 Qz131 Qz19b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz3a5 Qz4b.
Import Qz63 Qz191 Qz131.
Lemma reached_returning_bind_tail {F} root (start s t:state 64 F) key sh fn args q ret vs pc ls rt val mid:
reached root start (DecCall key sh fn args q)s ->
evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as (vs2 & p2 & ls2 & rt2 & v2 & z & last & A2 & L2 & _ & B2 & Site & _).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;exact Site.
Qed.
Lemma reached_after_void {F} root (start s t:state 64 F) fn args q ret vs pc ls rt value mid:
reached root start(Seq(Call(Some(None,None))fn args)q)s ->
evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args) in *;destruct(evaluate(call,s)) as [[r|] u] eqn:Run.
{ injection E as -> <-;exfalso;exact(falls_through_sound call eq_refl _ _ _ Run). }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs2 & pc2 & ls2 & sh2 & v2 & z & A2 & L2 & B2 & _ & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End Qz4ca.

Module Qz4cb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz29c Qz29b Qza6 Qz5f Qz3 Qz5 Qz17 Qz8c Qza8 Qz29a Qz1 Qzdb Qz7e Qz191 Qz1a2 Qz1c7 Qz131 Qz19b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz3a5 Qz191 Qz4b Qz63.
Definition message_clear:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition message_alloc:=DecCall(strlit "out") One(strlit "alloc")[Const(n2w 96)]
(Seq message_clear(Dec(strlit "frame")One(Const(n2w 0))route_site)).
Example message_setup_shape:message_wrapper=Seq Skip message_alloc.
Proof. reflexivity. Qed.
Local Opaque route_site guestAst guest_table evaluate.
Lemma clear_message_output {F} (s z:state 64 F) base pc ls sh value :
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+96<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros j J;refine(zeroed_word_range 96 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room Clear j J).
all:unfold has_word;change (locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz4ca.
Theorem message_routing_reached {F} (s t:state 64 F) base ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->aligned 3 base ->
evaluate(message_wrapper,s)=(Some(panSem.Return ret),t) ->
exists (route last:state 64 F),reached message_wrapper s route_site route /\has_word route(strlit "out")base /\gas_cell route base 80=panSem.Word(n2w 0) /\
gas_cell route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n heap_limit /\
code route=guest_table /\evaluate(route_site,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached message_wrapper s message_alloc s) by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & p & ls & rt & val & u & v & Args & Look & Body & Rest & ->).
pose proof(reached_returning_bind_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body) as AllocReach.
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body) as Cu.
apply(heap_alloc_return _ _ (n2w 96) _) in Body;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as (hp & At & Reserve & Ceiling & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp)) in At;rewrite Hp in At;injection At as <-.
pose proof(Reserve Lim) as Fits;change(w2n(n2w 96:word 64)) with 96 in Fits.
assert(Room:w2n base+96<=dimword 64) by(pose proof(w2n_lt heap_limit);lia).
set(nd:=set_var _ _ _) in Rest;destruct(call_then_return _ _ _ _ _ _ Rest) as (vs & pc & ls & sh & value & z & Args & L & Clear & Tail).
pose proof(reached_after_void _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear) as BeforeFrame.
cbn [extra.OPT_MMAP eval] in Args;unfold nd in Args;cbn [set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Cn:code nd=guest_table) by (unfold nd;cbn [set_var set_locals code];rewrite Cu;exact C).
pose proof(clear_message_output nd z base pc ls sh value Cn L Align Room Clear) as Words.
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval shape_of] in Tail.
lazymatch type of Tail with context[evaluate(route_site,?st)]=>set(route:=st) in * end.
destruct(evaluate(route_site,route)) as [r last] eqn:R;destruct(bool_decide _) in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=guest_table);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear) Cn).
Qed.
End Qz4cb.

Module Qz4cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz3a3 Qz51 Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Definition mark_output_tail:=copy_fields [(80,208);(88,224)] (panLang.Return(Var Local(strlit "out"))).


Lemma copy_snapshot_cell {F} (s t:state 64 F) di si tail out frame value ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->gas_cell s frame si=panSem.Word value ->
evaluate(copy_fields [(di,si)]tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\gas_cell u out di=panSem.Word value /\
forall addr,addr<>(out+n2w di)%w ->memory u addr=memory s addr.
Proof.
intros O Frame Cell R;destruct(return_after_store _ _ _ _ _ _ R) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & Read);pose proof(known_result_load s frame si v value Frame Cell Read) as ->.
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w di) O) Read Store) as (_ & V & Keep).
exists u;exact(conj Tail(conj(proj1(store_keeps_bindings _ _ _ _ Store))(conj V Keep))).
Qed.
Theorem publish_output_marks {F} (s t:state 64 F) out frame scratch saved ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(mark_output_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\gas_cell t out 80=panSem.Word scratch /\
exists published,gas_cell t out 88=panSem.Word published /\safe_frame_mark scratch published.
Proof.
intros O Frame S Fm Align Safe Run.
destruct(copy_snapshot_cell s t 80 208 _ out frame scratch ret O Frame S Run) as (u & Tail & L & SS & Keep).
assert(U:has_word u(strlit "out")out) by(unfold has_word;rewrite L;exact O).
assert(B:has_word u(strlit "frame")frame) by(unfold has_word;rewrite L;exact Frame).
assert(V:exists word,gas_cell u frame 224=panSem.Word word /\safe_frame_mark scratch word).
{ destruct(decide((frame+n2w 224)%w=(out+n2w 80)%w)) as [E|D].
- exists scratch;split;[unfold gas_cell;rewrite E;exact SS|].
destruct Safe as (Lo & Hi & _);unfold safe_frame_mark;repeat split;try assumption;lia.
- exists saved;unfold gas_cell;rewrite Keep by exact D;auto. }
destruct V as (word & Cell & Valid).
destruct(copy_snapshot_cell u t 88 224 _ out frame word ret U B Cell Tail) as (last & End & Loc & Mem & Rest).
change(evaluate(panLang.Return(Var Local(strlit "out")),last)=(Some(panSem.Return ret),t)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Loc,U in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[|exists word;exact(conj Mem Valid)]];change(memory last(out+n2w 80)%w=panSem.Word scratch).
rewrite Rest;[exact SS|intro Eq;pose proof(proj1(offset_equal out 80 88 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))Eq);discriminate].
Qed.
End Qz4cc.

Module Qz4cd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz51 Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Definition before_output_marks:=match result_suffix with Seq a(Seq b _) =>Seq a b|_=>panLang.Skip end.
Example mark_prefix_checked:all_returns(fun _=>false)before_output_marks=true /\writes_local_slots(strlit "out")[72;16;24;8]before_output_marks=true /\
framed(strlit "frame")before_output_marks=true /\framed(strlit "out")before_output_marks=true.
Proof. vm_compute;auto. Qed.
Lemma output_mark_path {F} (s t:state 64 F) ret:evaluate(result_suffix,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(before_output_marks,s)=(None,u) /\ evaluate(mark_output_tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct mark_prefix_checked as (Flow & _);unfold before_output_marks in Flow.
lazymatch eval hnf in result_suffix with Seq ?a(Seq ?b ?q)=>
change(all_returns(fun _=>false)(Seq a b)=true) in Flow;cbn [all_returns] in Flow;apply andb_true_iff in Flow as [Fa Fb];
intro E;change(evaluate(Seq a(Seq b mark_output_tail),s)=(Some(panSem.Return ret),t)) in E;
destruct(seq_return_after a _ s t ret (all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) a Fa) E) as (v & A & Last);
destruct(seq_return_after b _ v t ret (all_returns_sound (fun _=>false)(fun _=>False) ltac:(intros;discriminate) b Fb) Last) as (u & B & Tail);
exists u;split;[change(evaluate(Seq a b,s)=(None,u));rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B|exact Tail] end.
Qed.
Lemma suffix_output_marks {F} (s t:state 64 F) out frame scratch saved ret:
has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(result_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord out /\gas_cell t out 80=panSem.Word scratch /\
exists published,gas_cell t out 88=panSem.Word published /\safe_frame_mark scratch published.
Proof.
intros O Fm V M Sep Align Order Run;destruct(output_mark_path _ _ _ Run) as (u & Prefix & End).
destruct mark_prefix_checked as (_ & Foot & Frame & Out).
assert(Keep:forall i,List.In i[208;224] ->gas_cell u frame i=gas_cell s frame i).
{ intros i In;exact(proj2(local_slots_sound _ _ _ Foot s u None out _ O (fun j J=>Sep i j In J) (or_introl eq_refl) Prefix)). }
apply(publish_output_marks u t out frame scratch saved ret).
- unfold has_word;rewrite(framed_sound _ _ Out _ _ _ Prefix I);exact O.
- unfold has_word;rewrite(framed_sound _ _ Frame _ _ _ Prefix I);exact Fm.
- rewrite Keep by (left;reflexivity);exact V.
- rewrite Keep by (right;left;reflexivity);exact M.
- exact Align.
- exact Order.
- exact End.
Qed.
End Qz4cd.

Module Qz4ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Definition output_marks {F} (s:state 64 F) out scratch ret:=
ret=ValWord out /\gas_cell s out 80=panSem.Word scratch /\exists published,gas_cell s out 88=panSem.Word published /\safe_frame_mark scratch published.
Lemma after_result_mark_copies {F} (s t:state 64 F) out frame scratch saved ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->List.In j[72;16;24;8] ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(after_copies,s)=(Some(panSem.Return ret),t) ->output_marks t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe E;rewrite(proj1(proj2 result_shape)) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & value & mid & u & _ & Look & Body & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look) as ->.
assert(M:memory mid=memory s).
{ pose proof(@read_only_sound F (fun _=>false) ltac:(intros f H;discriminate H) (function_body guestFn_frame_state_gas_used) eq_refl
(set_locals ls(dec_clock s)) mid _ C Body) as MG;exact(f_equal fst MG). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(U:has_word entry(strlit "out")out /\has_word entry(strlit "frame")frame)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;assumption).
assert(Cell:forall i,gas_cell entry frame i=gas_cell s frame i) by(intro i;unfold gas_cell;change(memory mid (frame+n2w i)%w=memory s (frame+n2w i)%w);rewrite M;reflexivity).
exact(suffix_output_marks entry u out frame scratch saved ret (proj1 U)(proj2 U) (eq_trans(Cell _)S)(eq_trans(Cell _)A) Sep Align Safe Tail).
Qed.
Lemma copies_leave_marks {F} rows q (s t:state 64 F) out ret:has_word s(strlit "out")out ->
evaluate(copy_fields rows q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(q,u)=(Some(panSem.Return ret),t) /\code u=code s /\locals u=locals s /\
forall a,(forall d i,List.In(d,i)rows ->a<>(out+n2w d)%w) ->memory u a=memory s a.
Proof.
revert s;induction rows as [|[d i] rows IH];intros s O Run.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ Run) as (mid & W & T).
destruct(stored_value _ _ _ _ W) as (x & Read);destruct(scalar_load_word s _ x Read) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ out (n2w d) O) Read W) as (_ & _ & Keep).
pose proof(proj1(store_keeps_bindings _ _ _ _ W)) as L.
assert(Out:has_word mid(strlit "out")out) by(unfold has_word;rewrite L;exact O).
destruct(IH mid Out T) as (u & Q & C & Loc & Other).
exists u;split;[exact Q|split;[exact(eq_trans C(evaluate_code_invariant _ _ _ _ W))|split;[exact(eq_trans Loc L)|]]].
intros addr Away;rewrite Other;[apply Keep;exact(Away d i (or_introl eq_refl))|intros j n In;exact(Away j n(or_intror In))].
Qed.
Theorem completed_message_marks {F} (s t:state 64 F) out frame scratch saved ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "frame")frame ->
gas_cell s frame 208=panSem.Word scratch ->gas_cell s frame 224=panSem.Word saved ->
(forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w) ->
alignment.aligned 3 scratch ->safe_frame_mark scratch saved ->
evaluate(frame_results,s)=(Some(panSem.Return ret),t) ->output_marks t out scratch ret.
Proof.
intros C O Fm S A Sep Align Safe R;rewrite(proj1 result_shape) in R.
destruct(copies_leave_marks _ _ _ _ _ _ O R) as (u & Tail & Cu & Lu & Kept).
assert(Keep:forall i,List.In i[208;224] ->gas_cell u frame i=gas_cell s frame i).
{ intros i I;apply Kept;intros d a In;apply(Sep _ _ I).
cbn [result_copies List.In] in In;repeat destruct In as [E|In];try contradiction;injection E as <- <-;lia. }
apply(after_result_mark_copies u t out frame scratch saved ret (eq_trans Cu C));try (unfold has_word;rewrite Lu;assumption).
- rewrite Keep by (left;reflexivity);exact S.
- rewrite Keep by (right;left;reflexivity);exact A.
- intros i j I J;apply(Sep i j I);cbn [List.In] in J;lia.
- exact Align.
- exact Safe.
- exact Tail.
Qed.
End Qz4ce.

Module Qz4cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz2b2 Qz46.
Definition collision_stores:=match create_branch with DecCall _ _ _ _ (Seq(If _ p _) _)=>p|_=>Skip end.
Fixpoint write_output (rows:list(N*exp 64)) :prog 64:=match rows with
|[]=>panLang.Return(Var Local(strlit "out"))
|(d,e)::rest=>Seq(Store(increment(strlit "out")(n2w d))e)(write_output rest) end.
Definition collision_rows:list(N*exp 64):=[
(32,Const(n2w 12));(56,panLang.Load One(increment(strlit "msg")(n2w 48)));
(64,panLang.Load One(increment(strlit "msg")(n2w 40)));(40,Var Global(strlit "evm_empty"))].
Example collision_writes:collision_stores=write_output collision_rows.
Proof. reflexivity. Qed.
Lemma output_scalar_writes {F} rows (s t:state 64 F) base ret:
has_word s(strlit "out")base ->empty_word s ->
(forall d e,List.In(d,e)rows ->scalar_field [] e) ->
evaluate(write_output rows,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall a,(forall d e,List.In(d,e)rows ->a<>(base+n2w d)%w) ->memory t a=memory s a.
Proof.
revert s;induction rows as [|[d e] rest IH];intros s Out Empty Fields Run.
- cbn [write_output] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Out in Run;destruct(_<=?_) in Run;[injection Run as <- <-;auto|discriminate].
- destruct(return_after_store _ _ _ _ _ _ Run) as (mid & W & Tail).
destruct(stored_value _ _ _ _ W) as (v & V).
destruct(scalar_field_value [] s e v ltac:(intros k H;contradiction) Empty (Fields d e(or_introl eq_refl)) V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w d) Out) V W) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ W) as (L & G).
destruct(IH mid ltac:(unfold has_word;rewrite L;exact Out) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(intros j x H;apply(Fields j x(or_intror H))) Tail) as (Ret & Keep).
split;[exact Ret|intros a Away;rewrite Keep;[apply Other;exact(Away d e(or_introl eq_refl))|intros j x H;exact(Away j x(or_intror H))]].
Qed.
Theorem collision_output_marks {F} (s t:state 64 F) base ret :
has_word s(strlit "out")base ->empty_word s ->w2n base+96<=dimword 64 ->
evaluate(collision_stores,s)=(Some(panSem.Return ret),t) ->
ret=ValWord base /\forall i,List.In i[80;88] ->gas_cell t base i=gas_cell s base i.
Proof.
intros Out Empty Room Run;rewrite collision_writes in Run.
assert(Flds:forall d e,List.In(d,e)collision_rows ->scalar_field [] e).
{ intros d e H;cbn [collision_rows List.In] in H;repeat destruct H as [E|H];try contradiction;injection E as <- <-;reflexivity. }
destruct(output_scalar_writes _ _ _ _ _ Out Empty Flds Run) as (Ret & Keep).
split;[exact Ret|intros i I;apply Keep;intros d e D Eq].
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn [collision_rows List.In] in D;repeat destruct D as [E|D];try contradiction;injection E as <- <-;auto. }
apply(f_equal w2n) in Eq;cbn [List.In] in I;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz4cf.

Module Qz4d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz4b9 Qz196 Qze5.
Definition child_binding (name:mlstring)(p:prog 64):=match p with
|DecCall k One f _ _=>bool_decide(k=strlit "child" /\f=name)|_=>false end.
Definition creation_body:=function_body guestFn_process_create_message.
Definition lookup_child name root:=match prefix_target(child_binding name)[] root with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition creation_child_tail:=lookup_child(strlit "process_message") creation_body.
Example creation_child_site:prefix_target(child_binding(strlit "process_message"))[]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Example creation_returns_child:checked_return 12(strlit "child") creation_child_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma returning_bind_shape {F} key fn es q (s t:state 64 F) ret vs pc ls rt v z:
evaluate(DecCall key One fn es q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->shape_of v=One.
Proof.
intros E A L B;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,B in E;destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as (X & Y);apply bool_decide_spec in X,Y;auto.
Qed.
Lemma bind_tail_memory {F} k sh fn args q (s t:state 64 F) ret vs b ls rt val mid last:
evaluate(DecCall k sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(b,(ls,rt)) ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
evaluate(q,set_var k val(set_locals(locals s)mid))=(Some(panSem.Return ret),last) ->memory t=memory last.
Proof.
intros E A L B Q;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs2 & b2 & l2 & r2 & v2 & m2 & u & A2 & L2 & B2 & Q2 & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;rewrite Q in Q2;injection Q2 as <-;reflexivity.
Qed.
Theorem message_child_origin {F} root (start s t:state 64 F) p name args ps callee tail ret:
code s=guest_table ->reached root start p s ->
prefix_target(child_binding name)[]p=Some(DecCall(strlit "child")One name args tail) ->
FLOOKUP guest_table name=Some(ps,(callee,One)) ->checked_return 12(strlit "child") tail=true ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists child entry mid body_start last,ret=ValWord child /\reached root start callee entry /\
evaluate(callee,entry)=(Some(panSem.Return(ValWord child)),mid) /\reached root start tail body_start /\
memory body_start=memory mid /\evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros C Site Prefix D Check Run;destruct(checked_prefix_path _ _ _ _ Prefix _ _ _ _ _ Site Run) as (b & end_ & P & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ E) as (post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E) as (vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec).
assert(Cb:code b=guest_table) by (rewrite(reached_code _ _ _ _ At),<-(reached_code _ _ _ _ Site);exact C).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb D L) as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body)) as (child & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(body_start:=st) in * end.
pose proof(checked_return_sound 12(strlit "child") tail Check body_start last (Some(panSem.Return ret)) child ltac:(unfold body_start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Exec) as Eq.
exists child,(set_locals ls(dec_clock b)),mid,body_start,last;split;[exact Eq|split;[exact Reach|split;[exact Body|split;[exact TailSite|split;[reflexivity|split;[exact Exec|]]]]]].
pose proof(f_equal fst Data) as M;change(memory t=memory end_) in M;rewrite M.
exact(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec).
Qed.
End Qz4d0.

Module Qz4d1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Definition invokes_name fn (p:prog 64):=match p with Call _ f _ | DecCall _ _ f _ _=>bool_decide(f=fn)|_=>false end.
Definition message_named fn (f:funname):=bool_decide(f=fn).
Definition process_header(p:prog 64):=match p with Seq(If (Cmp asm.Lower (Const w) _) (Raise _ _) _) (Seq panLang.Skip (Dec k _ _ _))=>
bool_decide(w=n2w 1024) &&bool_decide(k=strlit "parent")|_=>false end.
Definition creation_header(p:prog 64):=match p with DecCall k _ f [] (Dec d _ _ (Seq (Call _ g _) _))=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&bool_decide(d=strlit "target") &&bool_decide(g=strlit "destroy_storage")|_=>false end.
Definition route_header(p:prog 64):=match p with Seq panLang.Skip (DecCall k _ f [Const n] (Seq (Call _ g _) (Dec d _ _ _)))=>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) &&bool_decide(g=strlit "memzero") &&bool_decide(d=strlit "frame")|_=>false end.
Definition plain_route f:=Call(Some(Some(Local,strlit "frame"),None))f[loc "msg"].
Definition create_route:=DecCall(strlit "child")One(strlit "process_message")[loc "msg"]creation_child_tail.
Definition system_route:=match prefix_target process_message_binding [] (function_body guestFn_process_unchecked_system_transaction) with Some q=>q|None=>panLang.Skip end.
Definition route_sites fn:=guest_sites(invokes_name fn) Qz1d.entry_call.
Definition caller_catalogue mark fn body (arg:mlstring) (sites:list(prog 64)):=
origins_checked mark no_origin (message_named fn) /\mark body=true /\mark Qz1d.entry_call=false /\
excludes_site(disallowed_parent mark no_origin)(fun _=>true) Qz1d.entry_call=true /\
FLOOKUP guest_table fn=Some([(strlit "msg",One)],(body,One)) /\route_sites fn=sites /\
List.Forall(fun site=>calls_here site fn [Var Local arg])sites.
Example process_callers:caller_catalogue process_header (strlit "process_message") process_body (strlit "msg") [create_route;plain_route(strlit "process_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example creation_callers:caller_catalogue creation_header (strlit "process_create_message") creation_body (strlit "msg") [plain_route(strlit "process_create_message")].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Example route_callers:caller_catalogue route_header (strlit "process_message_call") (function_body guestFn_process_message_call) (strlit "m") [system_route;invoke_message].
Proof. vm_compute;repeat split;repeat constructor. Qed.
Local Opaque guest_table guestAst.
End Qz4d1.

Module Qz4d2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Definition selects_frame f (p:prog 64):=match p with Call(Some(Some(Local,k),None))g _=>bool_decide(k=strlit "frame")&&bool_decide(g=f)|_=>false end.
Definition selects_child(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit "child")&&bool_decide(g=strlit "process_message")|_=>false end.
Definition to_dispatch:=[seq_second;binding_tail;seq_second;declaration_tail;seq_first].
Definition to_ordinary:=to_dispatch++[conditional_no].
Definition to_create:=to_dispatch++[conditional_yes;binding_tail;seq_second].
Definition to_child:=[binding_tail;declaration_tail;seq_second;seq_second;seq_second].
Definition route_body:=function_body guestFn_process_message_call.
Example ordinary_route_checked:unique_route to_ordinary (selects_frame(strlit "process_message")) route_body (plain_route(strlit "process_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_route_checked:unique_route to_create (selects_frame(strlit "process_create_message")) route_body (plain_route(strlit "process_create_message")).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example child_route_checked:unique_route to_child selects_child creation_body create_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz4d2.

Module Qz4d3.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz14f Qz4c.
Definition clear_store byte k:prog 64:=if byte:bool then StoreByte(copy_address k)(panLang.Const(n2w 0)) else Store(copy_address k)(panLang.Const(n2w 0)).
Inductive clear_block (d:N):prog 64->Prop:=
| clear_advance:clear_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| clear_write byte k tail:k<d -> clear_block d tail -> clear_block d (Seq(clear_store byte k) tail).
Lemma clear_block_writes {F} d p:clear_block d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);intros a R;reflexivity.
- destruct (seq_done _ _ _ _ E) as (u & Put & Tail).
pose proof (copy_address_eval s dst x k D X) as A.
assert (Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by (rewrite frame_slot_offset by lia;lia).
assert (Post:locals u=locals s /\ unchanged_around_bytes s u (w2n dst) size).
{ destruct byte;cbn [clear_store] in Put.
- destruct (byte_write_range _ _ _ _ _ _ _ A Inside Put) as (L & _ & O);auto.
- split;[exact(proj1(store_keeps_bindings _ _ _ _ Put))|intros a R].
destruct(stored_word _ _ _ (panLang.Const(n2w 0)) _ (n2w 0) A eq_refl Put) as (_ & _ & Other);apply Other;intros ->;lia. }
destruct Post as (L & O);assert (Du:has_word u (strlit "dst") dst) by (unfold has_word;rewrite L;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite L;exact X).
intros a Range;rewrite (IHclear_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_clear_block:=first [apply clear_advance|
lazymatch goal with |-clear_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (clear_write _ true k)
| |-clear_block _ (Seq (StoreByte _ _) _)=>apply (clear_write _ true 0)
| |-clear_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (clear_write _ false k)
| |-clear_block _ (Seq (Store _ _) _)=>apply (clear_write _ false 0) end;[lia|check_clear_block]].
Lemma clear_loop_segment {F} dst size full d p :
clear_block d p -> store_body p=true -> counter_effect (strlit "i") p=Some d ->
counter_effect (strlit "dst") p=Some 0 -> counter_effect (strlit "n") p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+size<=dimword 64 ->
@copy_segment F dst size (While (chunk_guard (strlit "i") (strlit "n") d full) p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t (x & Bound & Cur & D).
remember (size-x) as rem;revert x Heqrem s t Bound Cur D.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite (chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct (N.leb_spec (x+d) size) as [Go|Done].
2:{ injection E as <-;split;[exists x;auto|intros a R;reflexivity]. }
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof (stores_finish p (dec_clock s) Ordinary) as R;rewrite B in R;destruct r;contradiction || discriminate E. }
destruct Cur as [I Narg];pose proof (clear_block_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as Mem.
pose proof (counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
pose proof (counter_effect_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B in D';cbn [effect_post] in D';rewrite (proj1 WORD_ADD_0) in D'.
pose proof (counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B in N';cbn [effect_post] in N';rewrite (proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Lemma cleared_range {F} (s t:state 64 F) dst size ret :
has_word s (strlit "dst") dst -> has_word s (strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(function_body guestFn_memzero,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D Len Fit Room E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
assert (C:copy_cursor start dst size) by (exists 0;split;[lia|];unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (unchanged_around_bytes start last (w2n dst) size).
eapply (copy_prefix_tail dst size);[| |exact C|exact Run].
2:{ apply copy_prefix_tail;[|apply copy_prefix_tail;[|intros st en v _ R;rewrite (return_zero_state _ _ _ R);intros a H;reflexivity]].
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (clear_loop_segment dst size true 8)|apply (clear_loop_segment dst size false 1)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply copy_prefix_if,copy_prefix_seq.
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (clear_loop_segment dst size true 32)|apply (clear_loop_segment dst size true 8)];
[check_clear_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qz4d3.

Module Qz4d4.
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
Import Qz3 Qz1 Qz4d Qz49 Qz5 Qz60 Qza4 Qz14e Qz19 Qz2 Qz1b Qz46 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz14f Qz4c.
Import Qz4d3 Qza8 Qz17e Qz93 Qz15f.
Import Qz50.
Lemma memzero_keeps_globals {F}:@Qz93.global_frame F (function_body guestFn_memzero).
Proof. apply global_frame_decl;repeat first[apply global_frame_seq|apply global_frame_if|apply (@while_preserves_observation F _ globals)|apply elementary_globals;reflexivity]. Qed.
Definition dynamic_clear dst len:prog 64:=Call(Some(None,None))(strlit "memzero")[dst;len].
Lemma dynamic_clear_range {F} (s t:state 64 F) dst len base size:
code s=guest_table ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n base+size<=dimword 64 ->evaluate(dynamic_clear dst len,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n base) size.
Proof.
intros C D N Fit Room E;rewrite evaluate_eqn in E;cbn [dynamic_clear evaluate_body extra.OPT_MMAP] in E;rewrite D,N in E.
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,memzero_lookup_region in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_memzero,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as <-].
split;[reflexivity|split].
- exact(memzero_keeps_globals entry u _ C R).
- exact(cleared_range entry u base size _ eq_refl eq_refl Fit Room R).
Qed.
End Qz4d4.

Module Qz4d5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Definition allocated_operand {F}(s:state 64 F) msg:=exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n msg+176<=w2n hp /\cell_nat s msg 40<=200000000.
Lemma allocated_message_operand {F}(s:state 64 F) msg:allocated_operand s msg ->message_operand s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & End & Cap);split;[exists hp,fp,sp;auto|split;[unfold ordered_arenas in Ord;lia|exact Cap]]. Qed.
Definition out_path:=[seq_second;binding_tail;seq_second;declaration_tail].
Definition output_clear:=dynamic_clear(loc "out")(Const(n2w 96)).
Definition frame_local:=Dec(strlit "frame") One (Const(n2w 0)) route_site.
Definition after_output:=Seq output_clear frame_local.
Definition obtain_output:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)] after_output.
Lemma route_prefix_shape:route_body=Seq panLang.Skip obtain_output.
Proof. reflexivity. Qed.
Lemma follows_app {F} ds rest p(s:state 64 F) q t:
follows_route(ds++rest)p s q t ->exists b u,follows_route ds p s b u /\follows_route rest b u q t.
Proof.
revert p s;induction ds as[|d tail IH];intros p s H.
- exists p,s;split;[split;reflexivity|exact H].
- destruct H as(b & u & D & E & R);destruct(IH _ _ R) as(c & v & L & S);exists c,v;split;[exists b,u;auto|exact S].
Qed.
Local Opaque route_site evaluate guest_table guestAst.
Lemma output_prefix_funded {F} (s t:state 64 F) q msg:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_operand s msg ->
follows_route out_path route_body s q t ->q=route_site /\has_word t(strlit "msg")msg /\allocated_operand t msg.
Proof.
intros C Msg (hp & fp & sp & P & O & End & Gas) H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:Qz7e.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ exists(heap_next hp(n2w 96)),fp,sp;split;[unfold arena_pointers;cbn [set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[lia|]]].
unfold cell_nat,gas_cell in Gas|-*;cbn [set_var set_locals memory];rewrite Clean.
* cbn [set_var set_locals memory] in *;rewrite Mem;exact Gas.
* left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma ordinary_selector_state {F}(s t:state 64 F):
follows_route[seq_first;conditional_no]route_site s (plain_route(strlit "process_message")) t ->t=s.
Proof.
intros H;rewrite(proj2 wrapper_route) in H.
destruct H as(p & u & [= <-] & First & q & last & [= <-] & Branch & _ & <-).
inversion First;subst;inversion Branch;subst;reflexivity.
Qed.
Lemma output_prefix_slot {F} (entry u:state 64 F) p:code entry=guest_table ->
follows_route out_path route_body entry p u ->FLOOKUP(locals u)(strlit "msg")=FLOOKUP(locals entry)(strlit "msg") /\p=route_site.
Proof.
intros C Prefix;rewrite route_prefix_shape in Prefix.
destruct Prefix as(o & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & tail & [= <-] & Decl & Q & T);subst p u.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & A & L & _);injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- unfold after_output in Clear;inversion Clear;subst;unfold frame_local in Decl;inversion Decl;subst.
match goal with E:evaluate(output_clear,_)=(None,_) |- _=>pose proof(Qz3e.framed_sound (strlit "msg") output_clear eq_refl _ _ _ E Logic.I) as Keep end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz4d5.

Module Qz4d6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qz199 Qzd7.
Definition allocated_region {F}(s:state 64 F)(msg:word 64):=exists hp fp sp,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\w2n msg+176<=w2n hp.
Lemma region_globals {F}(s t:state 64 F) msg:globals t=globals s ->allocated_region s msg ->allocated_region t msg.
Proof. intros G(hp & fp & sp & Ptr & Ord & Range);exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|auto]. Qed.
Lemma region_funded {F}(s:state 64 F) msg:allocated_region s msg ->cell_nat s msg 40<=200000000 ->allocated_operand s msg.
Proof. intros(hp & fp & sp & Ptr & Ord & Range) Gas;exists hp,fp,sp;auto. Qed.
Theorem constructed_region {F}(s t:state 64 F) ret:code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists msg,ret=ValWord msg /\allocated_region t msg.
Proof.
intros C(hp & fp & sp & Ptr & Ord) E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) u hp fp sp _ C Ptr Ord L B) as(-> & Room & New & Order & Mem).
change(w2n hp+176<=w2n(heap_next hp(n2w 176))) in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m") hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
destruct(clear_branch_call entry z hp _ _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) L2 ltac:(unfold ordered_arenas in Ord;tauto) ltac:(pose proof(w2n_lt(heap_next hp(n2w 176)));lia) Clear) as(G & _).
pose proof(returned_expression _ _ _ _ End) as V;change(has_word entry(strlit "m")hp) in M;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists hp;split;[reflexivity|].
exists(heap_next hp(n2w 176)),fp,sp;split;[unfold arena_pointers;change(arena_pointers z (heap_next hp(n2w 176)) fp sp);unfold arena_pointers;rewrite G;exact New|auto].
Qed.
End Qz4d6.

Module Qz4d7.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qzc Qzf Qz10 Qzb.
Open Scope N_scope.

Section Analysis.
Variable charge : prog 64 -> N.
Variable allowance : mlstring -> N.
Definition event_cost (p:prog 64) := match p with
| Call _ _ _ | DecCall _ _ _ _ _ | Store _ _=>charge p | _=>0 end.
(** Loops may execute arbitrarily often if their bodies consume no events. *)
Fixpoint event_quote (p:prog 64) : option N :=
match p with
| Seq x y=>sum_grades (event_quote x) (event_quote y)
| If _ x y=>both_cost N.max (event_quote x) (event_quote y)
| Dec _ _ _ b=>event_quote b
| While _ b=>match event_quote b with Some 0=>Some 0 | _=>None end
| Call (Some(_,Some(_,(_,h)))) f _ | DecCall _ _ f _ h =>
prefix_grade (event_cost p + allowance f) (event_quote h)
| Call _ f _=>Some(event_cost p + allowance f)
| _=>Some (event_cost p) end.
Definition budget_ok (f:mlstring) (p:prog 64) :=
match event_quote p with Some n=>n<=?allowance f | None=>false end.
Definition table_ok (tab:fmap mlstring (list (mlstring*shape)*(prog 64*shape))) := forall f args p sh,
FLOOKUP tab f=Some(args,(p,sh)) -> budget_ok f p=true.
Lemma checked_updates rows tab :
forallb (fun row=>budget_ok (fst row) (fst (snd (snd row)))) rows=true ->
table_ok tab -> table_ok (FUPDATE_LIST tab rows).
Proof.
revert tab;induction rows as [|[f [args [p sh]]] rows IH];intros tab Q T;[exact T|].
apply Bool.andb_true_iff in Q as [B Q]. apply IH;[exact Q|].
intros fn ps body ret L;rewrite FLOOKUP_UPDATE in L;destruct (decide _) as [->|].
- injection L as <- <- <-;exact B.
- eapply T;exact L.
Qed.
Hypothesis guest_checked : table_ok guest_table.
Section Soundness.
Context {F:Type}.


Local Opaque guest_table evaluate.







End Soundness.
End Analysis.
End Qz4d7.

Module Qz4d8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qzc Qzf Qz10 Qzb.
Open Scope N_scope.

Import Qz4d7.

Definition system_entry := strlit "process_unchecked_system_transaction".
Definition entry_event (p:prog 64) : N :=
match p with
| Call _ f _ | DecCall _ _ f _ _ => if decide (f=system_entry) then 1 else 0
| _ => 0 end.
Definition body_allowance (f:mlstring) : N :=
if decide (f=strlit "process_checked_system_transaction") then 1 else
if decide (f=strlit "process_general_purpose_requests") then 4 else
if existsb (fun n=>bool_decide(f=n))
[strlit "execute_block";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";
strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";
strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"]
then 6 else 0.

Definition system_table_checked : table_ok entry_event body_allowance guest_table.
Proof. apply checked_updates;[vm_compute;reflexivity|intros f ps p sh L;discriminate L]. Qed.
End Qz4d8.

Module Qz4d9.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qz4d8 Qz4d7 Qz10 Qz3 Qz5 Qz193.
Open Scope N_scope.

Definition system_amount (bank:bool) : N := if bank then 97920*16 else 30000000.
Definition funding_rhs (bank:bool) : exp 64 := if bank then
Panop Mul [Const (n2w 97920);Const (n2w 16)] else Const (n2w 30000000).
Definition funding_store (bank:bool) : prog 64 :=
Store (Op Add [Var Local (strlit "m");Const (n2w (if bank then 48 else 40))]) (funding_rhs bank).












Lemma funding_value {F} bank (s:state 64 F) :
eval s (funding_rhs bank)=Some(ValWord (n2w (system_amount bank))).
Proof. destruct bank;reflexivity. Qed.
End Qz4d9.

Module Qz4da.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz4d9.
Fixpoint spine_route (mark:prog 64->bool)(p:prog 64):list lexical_edge:=
if mark p then [] else match p with
|Seq _ b=>seq_second::spine_route mark b|Dec _ _ _ b=>declaration_tail::spine_route mark b
|DecCall _ _ _ _ b=>binding_tail::spine_route mark b|_=>[] end.
Definition system_route_mark(p:prog 64):=match p with DecCall _ _ f _ (Seq panLang.Skip(Seq(Call _ g _) _))=>
bool_decide(f=strlit "process_message_call")&&bool_decide(g=strlit "incorporate_tx_into_block")|_=>false end.
Definition transaction_route_mark(p:prog 64):=match p with DecCall _ _ f _ (Dec k _ _ _)=>
bool_decide(f=strlit "process_message_call")&&bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition system_constructor:=match find_binding(strlit "m")(function_body guestFn_process_unchecked_system_transaction) with Some p=>p|None=>panLang.Skip end.
Definition transaction_constructor:=match find_binding(strlit "m")launch_tail with Some p=>p|None=>panLang.Skip end.
Definition system_to_message:=spine_route system_route_mark system_constructor.
Definition transaction_to_message:=spine_route transaction_route_mark transaction_constructor.
Example system_constructor_route:unique_route system_to_message system_route_mark system_constructor system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_constructor_route:unique_route transaction_to_message transaction_route_mark transaction_constructor invoke_message.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz4da.

Module Qz4db.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Definition system_fact {F}(paid:bool)(s:state 64 F) msg:=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
(paid=true ->gas_cell s msg 40=panSem.Word(n2w 30000000)).
Definition system_phase {F} paid ds p:=forall(s last:state 64 F) msg,system_fact paid s msg ->
follows_route ds p s system_route last ->system_fact true last msg.
Definition system_effect {F} paid next p:=forall(s t:state 64 F) msg,system_fact paid s msg ->evaluate(p,s)=(None,t) ->system_fact next t msg.
Lemma system_sequence {F} paid next a b ds:a<>b ->@system_effect F paid next a ->
@system_phase F next ds b ->@system_phase F paid (seq_second::ds)(Seq a b).
Proof.
intros Ne Fx More s last msg Fact (q & u & [= <-] & Edge & Steps).
inversion Edge;subst;[contradiction|];apply(More u last msg);[eapply Fx;eassumption|exact Steps].
Qed.
Lemma message_written {F} paid next s t msg off rhs:
system_fact paid (s:state 64 F) msg ->evaluate(Store(increment(strlit "m")(n2w off))rhs,s)=(None,t) ->
(next=true ->gas_cell t msg 40=panSem.Word(n2w 30000000)) ->system_fact next t msg.
Proof.
intros(Map & M & Region & _) W Keep;destruct(store_keeps_bindings _ _ _ _ W) as(L & G).
split;[eapply mapped_preserved;eassumption|split;[unfold has_word;rewrite L;exact M|split;[exact(region_globals s t msg G Region)|exact Keep]]].
Qed.
Lemma unpriced_store {F} off rhs:@system_effect F false false(Store(increment(strlit "m")(n2w off))rhs).
Proof. intros s t msg H W;eapply message_written;[exact H|exact W|discriminate]. Qed.
Lemma funding_write {F}:@system_effect F false true(funding_store false).
Proof.
intros s t msg H W;eapply message_written;[exact H|exact W|intro _H].
exact(proj1(proj2(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ (proj1(proj2 H))) (funding_value false s) W))).
Qed.
Lemma later_message_store {F} off e:40<off<176 ->@system_effect F true true(Store(increment(strlit "m")(n2w off))e).
Proof.
intros N s t msg H W;eapply message_written;[exact H|exact W|intro _H].
destruct H as(Map & M & (hp & fp & sp & Ptr & Ord & End) & Gas).
specialize(Gas eq_refl);unfold gas_cell in Gas|-*;rewrite <-Gas.
assert(Fit:w2n msg+176<=dimword 64) by(pose proof(w2n_lt hp);lia).
apply(store_above s t _ _ (msg+n2w off)%w (w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) W).
rewrite frame_slot_offset by lia;lia.
Qed.
Lemma system_skip {F}:@system_effect F true true panLang.Skip.
Proof. intros s t msg H W;rewrite evaluate_eqn in W;injection W as <-;exact H. Qed.
Lemma paid_end {F}:@system_phase F true [] system_route.
Proof. intros s last msg H (_ & <-);exact H. Qed.
Lemma system_table {F} key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
@system_phase F true ds b ->@system_phase F true (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last msg (Map & M & (hp & fp & sp & Ptr & Ord & End) & Paid) (q & u & [= <-] & Edge & Steps).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);
pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w 40)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Steps];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|].
intro _H;unfold gas_cell;cbn [set_var set_locals memory];rewrite Clean;exact(Paid eq_refl).
Qed.
End Qz4db.

Module Qz4dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz34f Qz469 Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz3e Qzdb Qz2cd Qz63 Qz64 Qz4d2 Qz5f Qz4b Qza6 Qz51 Qz4d4 Qz4bb Qz7f Qz46 Qza4 Qz17 Qz2c7 Qz3a5 Qz196.
Import Parameters.
Import lemmas.
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Lemma system_fields_shape:system_constructor=DecCall(strlit "m")One(strlit "msg_new")[]system_fields /\system_to_message=binding_tail::system_field_steps.
Proof. split;reflexivity. Qed.
Lemma installed_system_fields {F}:@system_phase F false system_field_steps system_fields.
Proof.
repeat first [exact paid_end|
eapply system_sequence;[discriminate|first[apply funding_write|apply unpriced_store|apply later_message_store;split;reflexivity|apply system_skip]|]|
apply system_table;[discriminate|discriminate|]].
Qed.
Local Opaque system_fields system_field_steps system_route guest_table.
End Qz4dc.

Module Qz4dd.
Import Base Classical.
Import words.
Import string.
Import finite_map.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz3 Qz5 Qz51 Qz17.
Open Scope N_scope.
Section SingleEffect.
Variable allow:mlstring->bool.
Variable writer:mlstring.
Fixpoint single_effect (p:prog 64):bool:=match p with
| Seq a b=>(read_only allow a && single_effect b)||(single_effect a && read_only allow b)
| If _ a b=>single_effect a && single_effect b
| Dec _ _ _ b=>single_effect b
| DecCall _ _ f _ b=>allow f && single_effect b
| Call (Some(None,None)) f _=>allow f || bool_decide(f=writer)
| _=>read_only allow p end.
Context {F:Type} (env:@read_env F allow).




Local Opaque guest_table evaluate read_only.


End SingleEffect.
End Qz4dd.

Module Qz4de.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Qz7e Qz17 Qz51 Qz52 Qz5.
Open Scope N_scope.

(** After a call, sequences containing only skips and returns need no
    further callee precondition. *)
Fixpoint needs_call_data (p:prog 64):bool:=match p with
| panLang.Skip|panLang.Return _=>false
| Seq a b=>needs_call_data a || needs_call_data b
| _=>true end.




Section Context.
Context {F:Type} (P:state 64 F->Prop)
(keep:forall s t,memory_globals t=memory_globals s -> P s -> P t)
(allow:mlstring->bool) (env:@read_env F allow).





End Context.
End Qz4de.

Module Qz4df.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz51 Qz52 Qz135 Qze4 Qz17 Qz3.

Lemma index_read_only {F}:@preserves_data F (function_body guestFn_precompile_index).
Proof.
apply (@read_only_sound F (grant (strlit "is_zero_bytes") no_reads)).
- apply grant_sound;[apply no_reads_sound|].
apply (read_only_entry no_reads _ _ _ _ zero_lookup_args no_reads_sound);reflexivity.
- vm_compute;reflexivity.
Qed.
Lemma index_declaration:FLOOKUP guest_table (strlit "precompile_index")=
Some([(strlit "addr",One)],(function_body guestFn_precompile_index,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
End Qz4df.

Module Qz4e0.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz4de Qz4df Qz2ee Qz13e Qz7e Qzce Qz1bb Qz3 Qz5 Qz345 Qz17 Qzd2 Qz7d Qz264 Qz51 Qz52 Qz300 Qzc.
Open Scope N_scope.

Local Opaque guest_table.
Definition index_allow:=grant(strlit "precompile_index")no_reads.
Lemma declaration_preserves_call {F} f ps b sh:
FLOOKUP guest_table f=Some(ps,(b,sh)) -> @preserves_data F b -> @preserves_call F f.
Proof.
intros D B vs p ls rt L;unfold lookup_code in L;rewrite D in L.
destruct(_ && _)%bool;[injection L as <- _ _;exact B|discriminate L].
Qed.
Lemma index_allow_sound {F}:@read_env F index_allow.
Proof.
apply grant_sound;[exact no_reads_sound|].
exact(declaration_preserves_call _ _ _ _ index_declaration index_read_only).
Qed.








Import Qz7c.



Local Opaque constructor_prices guest_table prologue_dispatch.
End Qz4e0.

Module Qz4e1.
Import asm.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz46.
Import Qz1a6.
Import Qz46d Qz4d Qze5 Qzd8 Qz2b2.
Import Qz2f1 Qz4c Qz51 Qz63.
Lemma unmetered_slot {F} (s t:state 64 F) ev rec tail offset:
current_chain s ev rec tail ->separated_records ev rec tail ->offset<280 ->~List.In offset gas_offsets ->
globals t=globals s ->(forall a,a<>(ev+n2w offset)%w ->memory t a=memory s a) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Chain) Place Bound Unused G Write;destruct(placed_basic _ _ _ Place) as (Room & Head & Stack).
assert(Outer:forall a,outside_live_frame ev a ->a<>(ev+n2w offset)%w) by(intros a Far;exact(separated_live_slot _ _ _ Far Room Bound)).
assert(Cells:chain_footprint ((ev,rec)::tail) (fun a=>a<>(ev+n2w offset)%w)).
{ intros f [<-|In].
- split.
+ intros i I Eq;apply(f_equal w2n) in Eq;assert(i<280) by(cbn [gas_offsets List.In] in I;intuition lia).
cbn [fst] in Eq;rewrite !frame_slot_offset in Eq by lia;apply Unused;replace offset with i by lia;exact I.
+ intros i I;apply Outer;exact(Head i I).
- exact(footprint_implies tail _ _ Outer Stack f In). }
split.
- split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]].
exact(transport_spill_chain _ _ _ _ _ _ Chain (fun f I=>proj2(Cells f I)) Write).
- exact(total_footprint _ _ _ _ Cells Write).
Qed.
Lemma scalar_slot_store {F} (s t:state 64 F) ev rec tail offset e r:
current_chain s ev rec tail ->separated_records ev rec tail ->offset<280 ->~List.In offset gas_offsets ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
evaluate(Store(gas_addr(strlit "ev")offset)e,s)=(r,t) ->
locals t=locals s /\current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros Ch Place Bound Unused Scalar E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(gas_address_eval s _ ev offset (proj1 Ch)) in E.
destruct(eval s e) as [v|] eqn:V in E;[|injection E as _ <-;auto].
destruct(Scalar v V) as (w & ->);cbn [ValWord flatten mem_stores] in E;unfold mem_store in E.
destruct(classical_dec _) in E;injection E as _ <-;[|auto].
split;[reflexivity|];lazymatch goal with |-current_chain ?u _ _ _ /\ _=>apply(unmetered_slot s u ev rec tail offset Ch Place Bound Unused eq_refl) end.
intros a Apart;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Qz4e1.

Module Qz4e2.
Import asm.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz46.
Import Qz1a6.
Import Qz46d Qz4d Qze5 Qzd8 Qz2b2.
Import Qz4c Qz51 Qz63.
Import Qz4e1 Qz29f Qza5 Qz52 Qz2df Qz2f1 Qz46e.
Definition chain_cap {F} ev rec tail cap (s:state 64 F):=current_chain s ev rec tail /\chain_weight s ((ev,rec)::tail)<=cap.
Definition typed_keys {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Lemma typed_binding {F} key keys (s t:state 64 F) w:
typed_keys keys s ->typed_keys (key::keys) (set_var key (ValWord w)(set_locals(locals s)t)).
Proof.
intros K x In;destruct(decide(x=key)) as [->|Dif].
- exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct In as [Eq|In];[congruence|];destruct(K x In) as (v & W);exists v;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Definition word_value keys (e:exp 64):bool:=match e with
|Var Local k=>existsb(fun x=>bool_decide(x=k))keys
|panLang.Const _|panLang.Load One _|Op _ _=>true|_=>false end.
Lemma word_value_sound {F} keys (s:state 64 F) e:
typed_keys keys s ->word_value keys e=true ->forall v,eval s e=Some v ->exists w,v=ValWord w.
Proof.
intros K Check v Read;destruct e;cbn [word_value] in Check;try discriminate Check.
- injection Read as <-;eauto.
- destruct v0;try discriminate Check;apply existsb_exists in Check as (x & In & Eq);apply bool_decide_spec in Eq;subst.
destruct(K _ In) as (w & W);cbn [eval] in Read;rewrite W in Read;injection Read as <-;eauto.
- destruct s0;try discriminate Check;exact(scalar_load_word _ _ _ Read).
- exact(op_returns_word _ _ _ _ Read).
Qed.

Section Cap.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64))(cap:N).
Let ok:=@chain_cap F ev rec tail cap.
Lemma cap_transport (s t:state 64 F):memory_globals t=memory_globals s ->ok s ->ok t.
Proof. intros Eq [Ch B];destruct(same_memory_chain s t _ _ _ Eq Ch) as (Ct & W);split;[exact Ct|lia]. Qed.
Hypothesis Place:separated_records ev rec tail.
Definition cap_calls (allow:mlstring->bool):=forall f vs b ls sh (s t:state 64 F) r,allow f=true ->
lookup_code guest_table f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Lemma cap_read_call {f} : @preserves_call F f ->forall vs b ls sh (s t:state 64 F) r,
lookup_code guest_table f vs=Some(b,(ls,sh)) ->mapped s ->ok s ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros Pure vs b ls sh s t r L M [Ch B] Run.
pose proof(Pure vs b ls sh L (set_locals ls(dec_clock s)) t r (proj1 M) Run) as Same.
destruct(same_memory_chain s t _ _ _ Same Ch) as (Ct & W);split;[exact Ct|lia].
Qed.
Lemma cap_charge_call vs b ls sh (s t:state 64 F) r:
lookup_code guest_table(strlit "charge_gas")vs=Some(b,(ls,sh)) ->mapped s ->ok s ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->ok t.
Proof.
intros L M [Ch B] Run;unfold lookup_code in L.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:A in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ T];apply bool_decide_spec in T.
assert(One:exists v,vs=[v]) by(inversion T as [|x y xs ys Eq Tl];subst;inversion Tl;subst;eauto).
destruct One as [v ->];destruct(single_arg_word _ _ T) as (amount & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Ch' & Same);destruct(every_placed_charge st t ev rec tail amount r M Ch' Place eq_refl Run) as (Ct & W);
change(chain_weight st ((ev,rec)::tail)) with (chain_weight s ((ev,rec)::tail)) in W end.
split;[exact Ct|lia].
Qed.
End Cap.
End Qz4e2.

Module Qz4e3.
Import asm.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz46.
Import Qz1a6.
Import Qz46d Qz4d Qze5 Qzd8 Qz2b2.
Import Qz4c Qz51 Qz63.
Import Qz4e1 Qz29f Qza5 Qz52 Qz2df Qz2f1 Qz46e.
Import Qz4e2 Qz2bf.
Definition write_field keys offsets (a e:exp 64):=match frame_offset a with Some w=>existsb(fun i=>w2n w=?i)offsets && word_value keys e|None=>false end.
Definition cap_prefix calls keys offsets (p:prog 64):=match p with
|Store a e=>write_field keys offsets a e
|Call(Some(None,None)) f _=>calls f
|_=>false end.
Fixpoint cap_check calls keys offsets (p:prog 64):bool:=match p with
|Dec k One _ b=>cap_check calls (k::keys) offsets b
|DecCall k One f _ b=>calls f && cap_check calls (k::keys) offsets b
|Seq a b=>cap_prefix calls keys offsets a && cap_check calls keys offsets b
|If _ a b=>cap_check calls keys offsets a && cap_check calls keys offsets b
|panLang.Return _|panLang.Skip|Raise _ _=>true
| _=>cap_prefix calls keys offsets p end.
Lemma field_address a off:frame_offset a=Some off ->a=gas_addr(strlit "ev")(w2n off).
Proof.
unfold frame_offset;intros Addr;repeat first [discriminate Addr|match type of Addr with context [if bool_decide ?P then _ else _] =>
destruct(bool_decide P) eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr] end|
match type of Addr with context [match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;unfold gas_addr;rewrite n2w_w2n;reflexivity.
Qed.
Section Check.
Context {F:Type} (ev rec:word 64) (tail:list(word 64*word 64)) (cap:N).
Let ok:=@chain_cap F ev rec tail cap.
Variable calls:mlstring->bool.
Variable offsets:list N.
Hypothesis Place:separated_records ev rec tail.
Hypothesis Off:forall i,List.In i offsets ->i<280 /\~List.In i gas_offsets.
Hypothesis Env:@cap_calls F ev rec tail cap calls.
Ltac move_cap st H:=eapply (cap_transport ev rec tail cap st _);[reflexivity|exact H].
Lemma checked_prefix keys p:cap_prefix calls keys offsets p=true ->forall(s t:state 64 F) r,
mapped s ->typed_keys keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t /\(r=None ->locals t=locals s).
Proof.
destruct p;cbn [cap_prefix];try discriminate.
- intros Q start fin r M K Ch E;unfold write_field in Q;lazymatch type of Q with context[frame_offset ?addr]=>destruct(frame_offset addr) as [off|] eqn:Addr in Q;[pose proof(field_address _ _ Addr) as Eq;subst addr|discriminate Q] end;apply Bool.andb_true_iff in Q as [A S];apply existsb_exists in A as (i & In & Same);apply N.eqb_eq in Same;subst i;set(i:=w2n off) in *.
destruct(Off i In) as (B & Unused);destruct Ch as (Chain & Limit).
destruct(scalar_slot_store start fin ev rec tail i _ r Chain Place B Unused (word_value_sound keys start _ K S) E) as (Loc & Ct & Eq);split;[split;[exact Ct|lia]|auto].
- destruct o as [[[dst|] [handler|]]|];try discriminate.
intros Q start fin r M K Ch E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;split;[move_cap start Ch|discriminate]].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;split;[move_cap start Ch|discriminate]].
destruct(clock start=?0);[injection E as <- <-;split;[move_cap start Ch|discriminate]|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [out u] eqn:B;pose proof(Env _ _ _ _ _ _ _ _ Q L M Ch B) as Cu.
destruct out as [res|];[destruct res|];try solve[injection E as <- <-;split;[move_cap u Cu|discriminate]].
destruct(negb _) in E;injection E as <- <-;split;try (move_cap u Cu);auto;discriminate.
Qed.
Theorem cap_check_sound p:forall keys,cap_check calls keys offsets p=true ->forall(s t:state 64 F) r,
mapped s ->typed_keys keys s ->ok s ->evaluate(p,s)=(r,t) ->ok t.
Proof.
induction p;intros keys Q start fin r M K Ch E;try solve[exact(proj1(checked_prefix keys _ Q start fin r M K Ch E))].
all:try solve[lazymatch type of E with evaluate(?pc,_)=_=>pose proof(read_only_sound _ no_reads_sound pc eq_refl start fin r (proj1 M) E) as Same;exact(cap_transport ev rec tail cap start fin Same Ch) end].
- destruct s;cbn [cap_check cap_prefix] in Q;try discriminate;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval start e) as [v|];[|injection E as _ <-;exact Ch];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as _ <-;exact Ch].
destruct v as [[w]| | ];try discriminate S.
destruct(evaluate(p,_)) as [out u] eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?st)=_=>assert(Cs:ok st) by(move_cap start Ch);
pose proof(IHp _ Q st u out M (typed_binding _ _ start start w K) Cs B) as Cu;move_cap u Cu end.
- cbn [cap_check] in Q;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,start)) as [out u] eqn:B;destruct(checked_prefix _ _ A start u out M K Ch B) as (Cu & Loc).
destruct out;[injection E as _ <-;exact Cu|];refine(IHp2 keys D u fin r (mapped_preserved _ _ _ _ B M) _ Cu E).
intros k In;destruct(K k In) as (w & W);exists w;unfold has_word;rewrite Loc;auto.
- cbn [cap_check] in Q;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval start e) as [[[w]| | ]|];try solve[injection E as _ <-;exact Ch].
destruct(negb _);[exact(IHp1 keys A _ _ _ M K Ch E)|exact(IHp2 keys D _ _ _ M K Ch E)].
- destruct s;cbn [cap_check cap_prefix] in Q;try discriminate;apply Bool.andb_true_iff in Q as [A D].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as _ <-;exact Ch].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as _ <-;exact Ch].
destruct(clock start=?0);[injection E as _ <-;move_cap start Ch|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [out u] eqn:B;pose proof(Env _ _ _ _ _ _ _ _ A L M Ch B) as Cu.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;move_cap u Cu].
destruct(_ && _)%bool eqn:S;[apply Bool.andb_true_iff in S as [S _];apply bool_decide_spec in S|injection E as _ <-;move_cap u Cu].
destruct v as [[w]| | ];try discriminate S.
destruct(evaluate(p,_)) as [o y] eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?st)=_=>assert(Cs:ok st) by(move_cap u Cu);
pose proof(IHp _ D st y o (mapped_preserved _ _ _ _ B M) (typed_binding _ _ start u w K) Cs Y) as Cy;move_cap y Cy end.
Qed.
End Check.
End Qz4e3.

Module Qz4e4.
Import asm.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz46.
Import Qz1a6.
Import Qz46d Qz4d Qze5 Qzd8 Qz2b2.
Import Qz4c Qz51 Qz63.
Import Qz4e1 Qz29f Qza5 Qz52 Qz2df Qz2f1 Qz46e.
Import Qz4e2.
Definition arithmetic_reads:=grant (strlit "words_of")(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)).
Lemma arithmetic_read_env {F}:@read_env F arithmetic_reads.
Proof.
assert(A:@preserves_call F(strlit "add_sat")).
{ apply(read_only_entry no_reads _ [(strlit "a",One);(strlit "b",One)] (function_body guestFn_add_sat) One);[vm_compute;reflexivity|exact no_reads_sound|reflexivity]. }
assert(E1:@read_env F(grant(strlit "add_sat")no_reads)) by(apply grant_sound;[exact no_reads_sound|exact A]).
assert(B:@preserves_call F(strlit "ceil32")).
{ apply(read_only_entry (grant(strlit "add_sat")no_reads) _ [(strlit "v",One)] (function_body guestFn_ceil32) One);[vm_compute;reflexivity|exact E1|reflexivity]. }
assert(E2:@read_env F(grant(strlit "ceil32")(grant(strlit "add_sat")no_reads))) by(apply grant_sound;assumption).
unfold arithmetic_reads;apply grant_sound;[exact E2|].
apply(read_only_entry (grant(strlit "ceil32")(grant(strlit "add_sat")no_reads)) _ [(strlit "n",One)] (function_body guestFn_words_of) One);[vm_compute;reflexivity|exact E2|reflexivity].
Qed.
Definition metered_arithmetic:=grant(strlit "charge_gas")arithmetic_reads.
Lemma metered_arithmetic_sound {F} ev rec tail cap:separated_records ev rec tail ->
@cap_calls F ev rec tail cap metered_arithmetic.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold metered_arithmetic,grant in A.
destruct(decide _) as [<-|Other].
- exact(cap_charge_call ev rec tail cap Place vs b ls sh s t r L M Ch Run).
- exact(cap_read_call ev rec tail cap (arithmetic_read_env f A) vs b ls sh s t r L M Ch Run).
Qed.
End Qz4e4.

Module Qz4e5.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2e4 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e Qz52.
Fixpoint precompile_target p (plan:pre_plan p) idx:option mlstring:=match plan with
|Last _=>None|Arm i f _ rest=>if word_cmp Equal idx i then Some f else precompile_target _ rest idx end.
Fixpoint pure_fallback p (plan:pre_plan p):bool:=match plan with Last q=>read_only no_reads q|Arm _ _ _ rest=>pure_fallback _ rest end.
End Qz4e5.

Module Qz4e6.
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
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Definition outer_step (p:prog 64):=match p with Seq (Assign Local _ _) (Dec k _ _ _)=>bool_decide(k=strlit "ujn")|_=>false end.
Fixpoint outer_visit (p:prog 64) : option (prog 64) := match p with
|While _ b=>if outer_step b then Some p else outer_visit b
|Seq a b|If _ a b=>match outer_visit a with Some v=>Some v|None=>outer_visit b end
|Dec _ _ _ b|DecCall _ _ _ _ b=>outer_visit b|_=>None end.
Definition outer_loop:=match outer_visit (function_body guestFn_divmnu) with Some p=>p|_=>panLang.Skip end.
Definition outer_decls:=match outer_loop with While _ (Seq _ d)=>d|_=>panLang.Skip end.
Example outer_shape : outer_loop=While (positive_guard (strlit "j")) (Seq (subtract_one(strlit "j")) outer_decls).
Proof. reflexivity. Qed.


Definition outer_body_price n:=1+(statement_steps(subtract_one(strlit "j"))+declaration_work outer_decls n).
Lemma outer_body_sound {F} n : corrected_region_price=Some n ->
@fine_budget F statement_steps (Seq (subtract_one(strlit "j")) outer_decls) (outer_body_price n).
Proof.
intros Price s r t k M E ok W.
refine (seq_after_work s _ _ (statement_steps(subtract_one(strlit "j"))) _ _ _ r t k E ok W).
- intros out fin v;apply (normal_quote_sound _ division_fine_seed_sound (subtract_one(strlit "j")) _ eq_refl s out fin v M).
- intros u Run;apply declaration_work_sound.
pose proof (mapped_preserved _ _ _ _ Run M) as U.
cbn [outer_decls outer_loop outer_visit outer_step function_body guestFn_divmnu body after_declarations];
intros a _ b _ c _ q _ rh _.
intros out fin v;apply (corrected_region_sound n Price (set_var (strlit "rhat") rh (set_var (strlit "qhat") q (set_var (strlit "ujn2") c (set_var (strlit "ujn1") b (set_var (strlit "ujn") a u))))) out fin v U).
Qed.
Definition revised_extra g p:=if outer_step p then option_map (fun n=>
(statement_steps(While g p)+outer_body_price n)*word_iterations) corrected_region_price
else division_loop_extra 2 g p.
Definition revised_division_work:=normal_quote_using revised_extra division_fine_seed (function_body guestFn_divmnu).
Lemma outer_price_sound {F} extra :
revised_extra (positive_guard (strlit "j")) (Seq (subtract_one(strlit "j")) outer_decls)=Some extra ->
@fine_budget F statement_steps outer_loop (statement_steps outer_loop+extra).
Proof.
unfold revised_extra;change (outer_step (Seq (subtract_one(strlit "j")) outer_decls)) with true.
destruct corrected_region_price as [n|] eqn:Price;[intros [= <-]|discriminate].
rewrite outer_shape;apply countdown_work_cap;[reflexivity|apply outer_body_sound,Price].
Qed.
Lemma revised_loops {F}:@loop_obligations revised_extra F (function_body guestFn_divmnu).
Proof.
cbv [function_body guestFn_divmnu body];cbn [loop_obligations];repeat split.
all:first [exact (@outer_price_sound F)|unfold revised_extra;apply division_loop_rule;[division_obligations|division_iterations]].
Qed.
Theorem revised_division_sound {F} n : revised_division_work=Some n ->
@fine_budget F statement_steps (function_body guestFn_divmnu) n.
Proof. apply normal_quote_using_sound;[apply division_fine_seed_sound|apply revised_loops]. Qed.
Example revised_divider_checked :
revised_division_work=Some 32326824860103683439012061490490577518825.
Proof. vm_compute;reflexivity. Qed.



Import Qzce Qzd6 Qzcf Qz90.
Definition divider_seed:summary_map:=FEMPTY |+ (strlit "divmnu",32326824860103683439012061490490577518825).
Lemma divider_seed_sound {F}:@normal_env F (normal_lookup divider_seed).
Proof.
assert (D:FLOOKUP guest_table (strlit "divmnu")=Some(map (fun k=>(strlit k,One)) ["q";"r";"u";"m";"v";"n"],(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
refine (@put_body_bound F _ _ _ _ _ _ _ D (revised_division_sound _ revised_divider_checked)).
intros f args p sh n L Q;apply (normal_seed_sound _ _ _ _ _ L);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q.
Qed.
Definition divider_names:=map strlit ["trap_with";"scratch_alloc";"memcpy";"stack_pop";"charge_gas";"stack_push";"pc_add";"u256_lt";"u256_to_digits";"digits_to_u256";
"digits_divmod";"u256_divmod";"u256_div";"op_div";"u256_mod";"op_mod";"u256_neg";"u256_abs";"u256_sdiv";"u256_smod";"op_sdiv";"op_smod"].
Definition divider_prices:=List.fold_left add_normal divider_names divider_seed.
Lemma divider_prices_sound {F}:@normal_env F (normal_lookup divider_prices).
Proof.
unfold divider_prices;generalize (@divider_seed_sound F);generalize divider_seed;induction divider_names as [|f rest IH];intros m S;[exact S|apply IH,add_normal_sound,S].
Qed.
End Qz4e6.

Module Qz4e7.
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
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Local Opaque evaluate.
Definition count_expr:exp 64:=Op Add [Op Sub [local_arg "m";local_arg "n"];panLang.Const(n2w 1)].
Definition init_outer:prog 64:=Assign Local (strlit "j") count_expr.
Definition packed_inputs {F} (s:state 64 F) (m n:word 64):=
mapped s /\ has_word s (strlit "m") m /\ has_word s (strlit "n") n.
Definition input_work {F} (p:prog 64) m n price:=forall s:state 64 F,packed_inputs s m n -> Qzd2.work_at s p price.

Lemma count_initial {F} (s t:state 64 F) m n :
has_word s (strlit "m") m -> has_word s (strlit "n") n ->
evaluate(init_outer,s)=(None,t) -> has_word t (strlit "j") ((m-n)+n2w 1)%w.
Proof.
intros M Nw E;destruct (assignment_state _ _ _ _ E) as (x & X & ->).
cbn [count_expr local_arg eval extra.OPT_MMAP] in X;rewrite M,Nw in X.
change (Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some x) in X;rewrite (proj1 WORD_ADD_0) in X;injection X as <-.
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma count_value (m n:word 64):w2n n<=w2n m -> w2n m+1<dimword 64 ->
w2n ((m-n)+n2w 1)%w=w2n m-w2n n+1.
Proof.
intros A B;change(w2n m+1<18446744073709551616) in B;unfold word_add;rewrite w2n_n2w,word_sub_w2n by (apply WORD_LS;exact A).
change (w2n(n2w 1:word 64)) with 1;rewrite N.mod_small;[reflexivity|change (w2n m-w2n n+1<18446744073709551616);lia].
Qed.
Definition packed_loop_price m n :=statement_steps outer_loop+
(statement_steps outer_loop+outer_body_price 1752440687144141325498)*(m-n+1).
Lemma initialized_outer {F} (s t:state 64 F) m n :
packed_inputs s m n -> w2n n<=w2n m -> w2n m+1<dimword 64 -> evaluate(init_outer,s)=(None,t) ->
Qzd2.work_at t outer_loop (packed_loop_price (w2n m) (w2n n)).
Proof.
intros (Map & M & Nw) A B Init;pose proof (count_initial s t m n M Nw Init) as J.
intros r z k Run NT W;unfold packed_loop_price;rewrite outer_shape in *.
rewrite <-(count_value m n A B),<-(ordered_index_word w2n _ _ _ J).
eapply (ranked_fine_work statement_steps _ _ (fun st j=>mapped st /\ j=ordered_index w2n st (strlit "j")) (outer_body_price 1752440687144141325498));
[|exact (conj (mapped_preserved _ _ _ _ Init Map) eq_refl)|exact Run|exact NT|exact W].
intros st j v res u [S ->] G nz clk Step ok;split.
- intros h H;exact (outer_body_sound _ region_price_checked (dec_clock st) res u h S Step ok H).
- destruct (positive_guard_word _ _ _ G nz) as (w & Slot & Pos).
rewrite (ordered_index_word _ _ _ _ Slot);destruct res as [res|];[destruct res|];try exact Pos.
all:pose proof (countdown_running (strlit "j") outer_decls (dec_clock st) u w _ eq_refl Slot Step ltac:(auto)) as After;
exists (ordered_index w2n u (strlit "j"));split;
[rewrite (ordered_index_word _ _ _ _ After),word_sub_w2n;[change (w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change (1<=w2n w);lia]
|split;[exact (mapped_preserved _ _ _ _ Step S)|reflexivity]].
Qed.

Definition simple_quote:=normal_quote_using (division_loop_extra 2) division_fine_seed.
Definition is_outer_start (p:prog 64):=match p with Seq _ (Seq (While _ b) _)=>outer_step b|_=>false end.
Definition outer_suffix:=match function_body guestFn_divmnu with
|Dec _ _ _ (Dec _ _ _ (Seq _ long))=>
let fix tail (p:prog 64):=if is_outer_start p then match p with Seq _ (Seq _ b)=>b|_=>panLang.Skip end
else match p with Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>tail b|_=>panLang.Skip end in tail long
|_=>panLang.Skip end.
Definition outer_start:=Seq init_outer (Seq outer_loop outer_suffix).
Definition start_price m n tail:=1+(statement_steps init_outer+(1+(packed_loop_price m n+tail))).
Lemma start_sound {F} m n tail : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@fine_budget F statement_steps outer_suffix tail -> @input_work F outer_start m n (start_price (w2n m) (w2n n) tail).
Proof.
intros Le Cap Tail s Inp;destruct Inp as (M & A & B);apply seq_after_work.
- intros r t k;apply (normal_quote_sound _ division_fine_seed_sound init_outer _ eq_refl s r t k M).
- intros u E;apply seq_after_work.
+ exact (initialized_outer s u m n (conj M (conj A B)) Le Cap E).
+ intros z L r t k;apply (Tail z r t k (mapped_preserved _ _ _ _ L (mapped_preserved _ _ _ _ E M))).
Qed.
Definition fresh_length k:=negb (bool_decide (k=strlit "m") || bool_decide (k=strlit "n")).
Lemma restore_lengths {F} (s t:state 64 F) k v m n : fresh_length k=true -> packed_inputs s m n -> mapped t ->
packed_inputs (set_var k v (set_locals(locals s)t)) m n.
Proof.
intros Good (Map & A & B) Mt;split;[exact Mt|].
unfold fresh_length in Good;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as [Km Kn].
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;destruct (decide _) as [Same|Diff];try assumption;subst;rewrite (proj2(bool_decide_spec _) eq_refl) in *;discriminate.
Qed.
Lemma seq_length_work {F} p tail m n a b :
framed (strlit "m") p=true -> framed (strlit "n") p=true ->
@fine_budget F statement_steps p a -> @input_work F tail m n b ->
@input_work F (Seq p tail) m n (1+(a+b)).
Proof.
intros Mfr Nfr Paid Tail s (M & A & B);apply seq_after_work.
- intros r t k;exact (Paid s r t k M).
- intros u E;apply Tail;split;[exact (mapped_preserved _ _ _ _ E M)|].
unfold has_word;rewrite (framed_sound _ _ Mfr _ _ _ E Logic.I),(framed_sound _ _ Nfr _ _ _ E Logic.I);auto.
Qed.
Lemma dec_length_work {F} k sh e tail m n b :
fresh_length k=true -> @input_work F tail m n b ->
@input_work F (Dec k sh e tail) m n (statement_steps (Dec k sh e tail)+b).
Proof.
intros Fresh Tail s Inputs r t j E ok W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E ok W).
intros v V z o h;apply Tail;exact (restore_lengths s s k v m n Fresh Inputs (proj1 Inputs)).
Qed.
Lemma bind_length_work {F} k sh f args tail m n a b :
fresh_length k=true -> division_fine_seed f=Some a -> @input_work F tail m n b ->
@input_work F (DecCall k sh f args tail) m n (statement_steps (DecCall k sh f args tail)+(a+b)).
Proof.
intros Fresh Price Tail s Inputs;apply (declaration_work_with_locals _ _ _ _ _ a b s (fun _=>True));[exact (proj1 Inputs)| |].
- intros ps p rt ls L;split;[|auto];intros r t h;exact (division_fine_seed_sound _ _ _ _ _ L Price (set_locals ls (dec_clock s)) r t h (proj1 Inputs)).
- intros u v Map _;apply Tail;exact (restore_lengths s u k v m n Fresh Inputs Map).
Qed.
Fixpoint packed_quote m n (p:prog 64):option N:=
if is_outer_start p then option_map (start_price m n) (simple_quote outer_suffix) else
match p with
|Seq a b=>prefix_grade 1 (sum_grades (simple_quote a) (packed_quote m n b))
|Dec _ _ _ b=>prefix_grade (statement_steps p) (packed_quote m n b)
|DecCall _ _ f _ b=>prefix_grade (statement_steps p) (sum_grades (division_fine_seed f) (packed_quote m n b))
|_=>None end.

Fixpoint spine_checks {F} (p:prog 64) : Prop :=
if is_outer_start p then p=outer_start /\ @loop_obligations (division_loop_extra 2) F outer_suffix else
match p with
|Seq a b=>framed (strlit "m") a=true /\ framed (strlit "n") a=true /\
@loop_obligations (division_loop_extra 2) F a /\ @spine_checks F b
|Dec k _ _ b|DecCall k _ _ _ b=>fresh_length k=true /\ @spine_checks F b
|_=>False end.
Lemma packed_quote_sound {F} m n p price : w2n n<=w2n m -> w2n m+1<dimword 64 ->
@spine_checks F p -> packed_quote (w2n m) (w2n n) p=Some price -> @input_work F p m n price.
Proof.
intros Le Cap;revert price;induction p;intros price C Q;cbn [spine_checks] in C;cbn [packed_quote] in Q;
match type of C with context [if is_outer_start ?cmd then _ else _]=>destruct (is_outer_start cmd) eqn:Mark end;
try solve [destruct C as (Eq & Checks);rewrite Eq;
destruct (simple_quote outer_suffix) as [b|] eqn:T;[injection Q as <-|discriminate];
apply start_sound;[exact Le|exact Cap|exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ Checks T)]];try contradiction.
- destruct C as (Fresh & Chk);destruct (packed_quote _ _ p) as [b|] eqn:B;[injection Q as <-|discriminate].
apply dec_length_work;[exact Fresh|apply IHp;[exact Chk|reflexivity]].
- destruct C as (M & Nw & Chk & Rest);destruct (simple_quote p1) as [a|] eqn:A,(packed_quote _ _ p2) as [b|] eqn:B;try discriminate.
injection Q as <-;apply seq_length_work;[exact M|exact Nw|exact (normal_quote_using_sound _ _ division_fine_seed_sound _ _ Chk A)|apply IHp2;[exact Rest|reflexivity]].
- destruct C as (Fresh & Rest);match type of Q with context [division_fine_seed ?f]=>destruct (division_fine_seed f) as [a|] eqn:A end;destruct (packed_quote _ _ p) as [b|] eqn:B;try discriminate.
injection Q as <-;apply bind_length_work;[exact Fresh|exact A|apply IHp;[exact Rest|reflexivity]].
Qed.
Lemma packed_spine_checked {F}:@spine_checks F (function_body guestFn_divmnu).
Proof.
cbv [function_body guestFn_divmnu body];cbn [spine_checks is_outer_start outer_step];repeat split;
first [reflexivity|division_obligations|unfold outer_suffix;cbn [function_body guestFn_divmnu body is_outer_start outer_step];division_obligations].
Qed.

Definition limb_counts:list N:=[0;1;2;3;4;5;6;7;8].
Lemma limb_counts_cover n:n<=8 -> List.In n limb_counts.
Proof. cbn [limb_counts List.In];lia. Qed.
Definition packed_divider_cap:=39660499759751141272831.
Definition checked_packed_prices:=forallb (fun m=>forallb (fun n=> if n<=?m then
match packed_quote m n (function_body guestFn_divmnu) with Some price=>price<=?packed_divider_cap|_=>false end
else true) limb_counts) limb_counts.
Example packed_prices_checked:checked_packed_prices=true.
Proof. vm_compute;reflexivity. Qed.
Theorem packed_divider_sound {F} (s:state 64 F) m n :
packed_inputs s m n -> w2n n<=w2n m -> w2n m<=8 ->
Qzd2.work_at s (function_body guestFn_divmnu) packed_divider_cap.
Proof.
intros Inputs Le Cap;pose proof packed_prices_checked as Check;unfold checked_packed_prices in Check.
apply forallb_forall with (x:=w2n m) in Check;[|apply limb_counts_cover;lia].
apply forallb_forall with (x:=w2n n) in Check;[|apply limb_counts_cover;lia].
rewrite (proj2(N.leb_le _ _) Le) in Check.
destruct (packed_quote _ _ _) as [p|] eqn:Price;[apply N.leb_le in Check|discriminate].
intros r t k E NT W;pose proof (packed_quote_sound m n _ p Le ltac:(change(w2n m+1<18446744073709551616);lia) packed_spine_checked Price s Inputs r t k E NT W);lia.
Qed.

Import Qz7e.
End Qz4e7.

Module Qz4e8.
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
Import Qz32 Qz2 Qz1 Qz5 Qz40 Qz3f Qzc0 Qz7d Qzb Qz7b Qzc Qz3 Qz17 Qz1f Qz7c Qz10.
Open Scope N_scope.

Import asm.
Import Qz13 Qzc1 Qzc2 Qz3e Qz33 Qz60.
Import Qzc3 Qz33d Qz2ff Qzd2 Qzfe Qz5d Qzbc.
Import Qz4e6 Qz2fe Qz2ab.
Import Qz4e7 Qz14b Qz7e Qz2fd Qz11 Qzce.
Local Opaque evaluate guest_table.
Lemma actual_binding {F} (s:state 64 F) key sh f args tail a b :
(forall p ls rt,entry_call s f args p ls rt ->
let entry:=set_locals ls (dec_clock s) in
Qzd2.work_at entry p a /\
forall value mid,evaluate(p,entry)=(Some(panSem.Return value),mid) ->
Qzd2.work_at (set_var key value (set_locals(locals s)mid)) tail b) ->
Qzd2.work_at s (DecCall key sh f args tail) (statement_steps (DecCall key sh f args tail)+(a+b)).
Proof.
intros Paid r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection W as <-;lia].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection W as <-;lia].
destruct (clock s=?0) eqn:C;[injection W as <-;lia|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call s f args pc ls rt) by (exists vs;auto).
destruct (Paid pc ls rt Entry) as (Body & Tail).
set (st:=set_locals ls (dec_clock s)) in *;destruct (evaluate(pc,st)) as [out u] eqn:R.
assert (Ok:out<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps pc st) as (j & J);rewrite J in W.
pose proof (Body _ _ _ R Ok J) as BP;destruct out as [exit|];[destruct exit|];try solve [injection W as <-;lia].
destruct (_ && _)%bool;[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry]=>set (next:=entry) in * end.
destruct (source_work_total statement_steps tail next) as (h & H);rewrite H in W.
destruct (evaluate(tail,next)) as [res z] eqn:T;injection E as <- _.
pose proof (Tail _ _ eq_refl _ _ _ T Nt H);injection W as <-;lia.
Qed.
Definition scan_charge k ptr len p a b:=statement_steps(length_bind k ptr len p)+(a+b).
Lemma scan_with_result {F} (s:state 64 F) key ptr len p (count:word 64) b :
mapped s -> eval s len=Some(ValWord count) -> w2n count<=8 ->
(forall (mid:state 64 F) w, mapped mid -> w2n w<=w2n count ->
Qzd2.work_at (set_var(strlit key)(ValWord w)(set_locals(locals s)mid)) p b) ->
Qzd2.work_at s (length_bind key ptr len p) (scan_charge key ptr len p 183 b).
Proof.
intros M Read Cap Tail;apply actual_binding;intros pc ls rt Entry st.
destruct (digits_length_entry s _ _ _ _ _ _ (proj1 M) Read Entry) as (-> & Slot).
split;[intros r t k E ok W;pose proof (digits_length_work st t count r k Slot E ok W);lia|].
intros v u E;destruct (digits_length_result st u count v Slot E) as (w & -> & B);apply Tail;[exact (mapped_preserved _ st u _ E M)|exact B].
Qed.
Definition compare_lengths {F} (s:state 64 F) (mm n:word 64):=mapped s /\ has_word s (strlit "mm") mm /\ has_word s (strlit "n") n.
Lemma priced_divide_call {F} (s:state 64 F) mm n :
compare_lengths s mm n -> w2n n<=w2n mm -> w2n mm<=8 ->
Qzd2.work_at s divide_call (statement_steps divide_call+packed_divider_cap).
Proof.
intros (Map & MM & Nw) Le Cap;apply discard_call_work;intros vs pc ls rt A L.
destruct (divide_arguments s n mm vs Nw MM A) as (q & r & u & v & ->).
assert (D:FLOOKUP guest_table (strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by (vm_compute;reflexivity).
rewrite (proj1 Map) in L;destruct (division_lookup _ _ _ _ _ _ _ _ _ _ _ D L) as (-> & DM & DN).
exact (packed_divider_sound (set_locals ls (dec_clock s)) mm n (conj Map (conj DM DN)) Le Cap).
Qed.

Definition wrapper_quote:=normal_quote (normal_lookup divider_prices).
Definition clear_q:=match scan_suffix with Dec _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition reset_i:=match division_tail with Seq a _=>a|_=>panLang.Skip end.
Definition clear_r:=match division_tail with Seq _ (Seq a _)=>a|_=>panLang.Skip end.
Example scan_blocks : scan_suffix=Dec (strlit "i") One (panLang.Const(n2w 0))
(Seq clear_q (Seq shorter (Seq reset_i (Seq clear_r (Seq divide_call finish_digits))))).
Proof. reflexivity. Qed.
Lemma same_lengths {F} p (s t:state 64 F) mm n : framed (strlit "mm") p=true -> framed (strlit "n") p=true ->
compare_lengths s mm n -> evaluate(p,s)=(None,t) -> compare_lengths t mm n.
Proof.
intros A B (Map & M & Nw) E;split;[exact (mapped_preserved _ _ _ _ E Map)|].
unfold has_word;rewrite (framed_sound _ _ A _ _ _ E Logic.I),(framed_sound _ _ B _ _ _ E Logic.I);auto.
Qed.
Lemma wrapper_price_at {F} (s:state 64 F) p k : wrapper_quote p=Some k -> mapped s -> Qzd2.work_at s p k.
Proof. intros Q M r t h;exact (normal_quote_sound _ divider_prices_sound _ _ Q s r t h M). Qed.
Lemma shorter_falls {F} (s t:state 64 F) mm n : compare_lengths s mm n ->
evaluate(shorter,s)=(None,t) -> t=s /\ w2n n<=w2n mm.
Proof.
intros (_ & M & Nw) E;rewrite evaluate_eqn in E;cbn [shorter evaluate_body below local_arg eval] in E;rewrite M,Nw in E.
cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;destruct (N.ltb_spec (w2n mm) (w2n n)).
- change (evaluate(panLang.Call None (strlit "digits_to_u256") [local_arg "u"],s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _);[|discriminate].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|discriminate];destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[o|] z];[destruct o|];try discriminate;destruct (negb _) in E;discriminate.
- change (evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto.
Qed.
Definition call_and_finish:=1+((statement_steps divide_call+packed_divider_cap)+46).
Definition after_guard_price:=1+(2+(1+(132+call_and_finish))).
Definition scan_suffix_price:=2+(1+(260+(1+(50+after_guard_price)))).
Local Opaque packed_divider_cap divider_prices.
Lemma scan_suffix_sound {F} (s:state 64 F) mm n :
compare_lengths s mm n -> w2n mm<=8 -> Qzd2.work_at s scan_suffix scan_suffix_price.
Proof.
intros (Map & M & Nw) Cap;rewrite scan_blocks;intros r t k E NT W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V rstate out cost;set (u:=set_var (strlit "i") v s).
assert (U:compare_lengths u mm n) by (split;[exact Map|];unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
refine (seq_after_work u _ _ 260 _ (wrapper_price_at u clear_q 260 eq_refl Map) _ out rstate cost).
intros z Q;pose proof (same_lengths clear_q u z mm n eq_refl eq_refl U Q) as Z.
apply (seq_after_work z _ _ 50 after_guard_price (wrapper_price_at z shorter 50 eq_refl (proj1 Z))).
intros zz Fall;destruct (shorter_falls z zz mm n Z Fall) as (-> & Le).
apply (seq_after_work z _ _ 2 _ (wrapper_price_at z reset_i 2 eq_refl (proj1 Z))).
intros y Reset;pose proof (same_lengths reset_i z y mm n eq_refl eq_refl Z Reset) as Y.
apply (seq_after_work y _ _ 132 call_and_finish (wrapper_price_at y clear_r 132 eq_refl (proj1 Y))).
intros w Clear;pose proof (same_lengths clear_r y w mm n eq_refl eq_refl Y Clear) as I.
apply (seq_after_work w _ _ _ 46 (priced_divide_call w mm n I Le Cap)).
intros fin Divide;exact (wrapper_price_at fin finish_digits 46 eq_refl (mapped_preserved _ _ _ _ Divide (proj1 I))).
Qed.
Definition pair_price:=scan_charge "n" "v" (panLang.Const(n2w 8))
(length_bind "mm" "u" (local_arg "m") scan_suffix) 183
(scan_charge "mm" "u" (local_arg "m") scan_suffix 183 scan_suffix_price).
Lemma scan_pair_sound {F} (s:state 64 F) m : mapped s -> has_word s (strlit "m") m -> w2n m<=8 ->
Qzd2.work_at s scan_pair pair_price.
Proof.
intros Map M Cap;apply (scan_with_result s _ _ _ _ (n2w 8));[exact Map|reflexivity|reflexivity|].
intros mid n Md Ncap;set (u:=set_var (strlit "n") (ValWord n) (set_locals(locals s)mid)).
assert (Read:eval u (local_arg "m")=Some(ValWord m)) by
(unfold u,local_arg;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M).
apply (scan_with_result u _ _ _ _ m);[exact Md|exact Read|exact Cap|].
intros z mm Mz Len;apply (scan_suffix_sound _ mm n);[|lia].
split;[exact Mz|];unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Definition pack_digits:prog 64:=panLang.Call (Some(None,None)) (strlit "u256_to_digits") [local_arg "v";local_arg "d"].


Definition wrapper_cap:=declaration_work scan_body (1+(75+pair_price)).
Lemma packed_wrapper {F} (s:state 64 F) m : mapped s -> has_word s (strlit "m") m -> w2n m<=8 ->
Qzd2.work_at s scan_body wrapper_cap.
Proof.
intros Map M Cap;apply declaration_work_sound.
cbn [scan_body function_body guestFn_digits_divmod body after_declarations];intros q _ r _ v _.
set (u:=set_var (strlit "v") v (set_var (strlit "r") r (set_var (strlit "q") q s))).
apply (seq_after_work u pack_digits scan_pair 75 pair_price (wrapper_price_at u pack_digits 75 eq_refl Map)).
intros z Run;apply (scan_pair_sound z m (mapped_preserved _ _ _ _ Run (Map:mapped u)));[|exact Cap].
unfold has_word;rewrite (framed_sound (strlit "m") pack_digits eq_refl _ _ _ Run Logic.I).
unfold u;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact M.
Qed.

Import Qzd6 Qz90.
Definition packed_binding_site (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Fixpoint u256_quote (p:prog 64) :option N:=
match p with
|Seq a b=>prefix_grade 1 (sum_grades (wrapper_quote a) (u256_quote b))
|Dec _ _ _ b=>prefix_grade (statement_steps p) (u256_quote b)
|DecCall _ _ f _ b=>prefix_grade (statement_steps p)
(if packed_binding_site p then sum_grades (Some wrapper_cap) (wrapper_quote b)
else sum_grades (normal_lookup divider_prices f) (u256_quote b))
|_=>wrapper_quote p end.

Definition packed_decl : FLOOKUP guest_table (strlit "digits_divmod")=
Some(scan_params,(scan_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma literal_packed_bind {F} key sh p b:wrapper_quote p=Some b ->
@fine_budget F statement_steps (DecCall key sh (strlit "digits_divmod") packed_args p)
(statement_steps(DecCall key sh (strlit "digits_divmod") packed_args p)+(wrapper_cap+b)).
Proof.
intros Tail s r t k M;refine (actual_binding s _ _ _ _ _ _ _ _ r t k);intros pc ls rt (args & A & L & _) st.
destruct (packed_values s args A) as (u & d & ->);rewrite (proj1 M) in L.
destruct (scan_lookup _ _ _ _ _ _ _ _ packed_decl L) as (-> & Len).
split;[exact (packed_wrapper st (n2w 8) M Len ltac:(reflexivity))|].
intros v z E;apply wrapper_price_at;[exact Tail|exact (mapped_preserved _ st z _ E M)].
Qed.
Fixpoint literal_sites (p:prog 64):Prop:=match p with
|Seq _ b|Dec _ _ _ b=>literal_sites b
|DecCall _ _ f args b=>if packed_binding_site p then f=strlit "digits_divmod" /\ args=packed_args else literal_sites b
|_=>True end.
Lemma u256_quote_sound {F} p n : literal_sites p -> u256_quote p=Some n -> @fine_budget F statement_steps p n.
Proof.
revert n;induction p;intros price Check Q;cbn [u256_quote] in Q;
try solve [apply normal_quote_sound with (callee:=normal_lookup divider_prices);[exact divider_prices_sound|exact Q]].
- destruct (u256_quote p) as [n|] eqn:N;[injection Q as <-|discriminate].
intros st r t k M E NT W;refine (fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W).
intros v V u o h;exact (IHp n Check eq_refl (set_var m v st) o u h M).
- destruct (wrapper_quote p1) as [a|] eqn:A,(u256_quote p2) as [b|] eqn:B;try discriminate.
injection Q as <-;intros st r t k M;refine (seq_after_work st _ _ _ _ (wrapper_price_at st p1 a A M) _ r t k).
intros u Run o fin h;exact (IHp2 b Check eq_refl u o fin h (mapped_preserved _ _ _ _ Run M)).
- cbn [literal_sites] in Check;destruct (packed_binding_site _) eqn:Is in Check,Q.
+ destruct Check as (-> & ->);destruct (wrapper_quote p) as [b|] eqn:B;[injection Q as <-|discriminate].
apply literal_packed_bind,B.
+ destruct (normal_lookup divider_prices m0) as [a|] eqn:A,(u256_quote p) as [b|] eqn:B;try discriminate Q.
injection Q as <-;intros st r t k M;refine (declaration_work_with_locals _ _ _ _ _ a b st (fun _=>True) M _ _ r t k).
* intros ps pc rt ls D;split;[|auto];intros o u h;exact (divider_prices_sound _ _ _ _ _ D A (set_locals ls (dec_clock st)) o u h M).
* intros u v Map _ o fin h;exact (IHp b Check eq_refl (set_var m v (set_locals(locals st)u)) o fin h Map).
Qed.
Definition u256_packed_price:=u256_quote (function_body guestFn_u256_divmod).
Example u256_sites_checked:literal_sites (function_body guestFn_u256_divmod).
Proof. repeat split;reflexivity. Qed.
Definition packed_summary:summary_map:=FEMPTY |+ (strlit "u256_divmod",39660499759751141276386).
Example u256_price_checked:u256_packed_price=Some 39660499759751141276386.
Proof. vm_compute;reflexivity. Qed.
Definition packed_dispatch_table:=List.fold_left add_normal divider_names packed_summary.
Lemma packed_dispatch_table_sound {F}:@normal_env F (normal_lookup packed_dispatch_table).
Proof.
assert (D:FLOOKUP guest_table (strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(function_body guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One]))) by (vm_compute;reflexivity).
assert (Seed:@normal_env F (normal_lookup packed_summary)).
{ refine (@put_body_bound F _ _ _ _ _ _ _ D (u256_quote_sound _ _ u256_sites_checked u256_price_checked)).
intros f ps p sh n L Q;apply (normal_seed_sound _ _ _ _ _ L);unfold normal_lookup in Q;rewrite FLOOKUP_EMPTY in Q;exact Q. }
unfold packed_dispatch_table;generalize Seed;generalize packed_summary;induction divider_names as [|f rest IH];intros table Env;[exact Env|apply IH,add_normal_sound,Env].
Qed.
End Qz4e8.

Module Qz4e9.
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
Import SourceSemantics.
Import Qz126 Qz1a8 Qzdb Qz180 Qz49 Qz7f Qz64 Qz152 Qz1 Qz5 Qz3 Qz124 Qz63 Qz125 Qz90 Qzce Qz4e8 Qz4e6 Qz10 Qzc Qz17 Qz1a0 Qz3c.
Open Scope N_scope.
Local Opaque evaluate guest_table.



Definition pop_decl:=Comb[One;One;One;One].
Lemma stack_lookup:FLOOKUP guest_table (strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,pop_decl)).
Proof. vm_compute;reflexivity. Qed.

Definition direct_debit (p:prog 64):=match first_debit p with Some(exist _ (w,_) _)=>Some w|None=>None end.


Fixpoint stack_debit (p:prog 64) :option (word 64):=match p with
| DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then stack_debit q else None
| Seq _ _=>direct_debit p | _=>None end.














Definition leaf_stack_debit (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64) :=
match nullary_name leaf with Some(exist _ f _)=>
match FLOOKUP tab f with Some([],(p,One))=>stack_debit p|_=>None end |_=>None end.




Local Opaque dispatch_route dispatcher leaf_stack_debit.
End Qz4e9.

Module Qz4ea.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2ce Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz17 Qz2c1.
Import Qz2dc.
Import Qz2dd Qz2e0.
Import Qz2e1 Qz2e2 Qz2b2 Qz2de.
Import alignment.

Import Parameters SourceSemantics.
Import Qz46 Qze5 Qz2e3 Qz2da.
Import Qz2e4.
Lemma parent_cells_above parent prev rest floor:
separated_records parent prev rest ->floor<=w2n prev ->
chain_footprint ((parent,prev)::rest) (fun a=>floor<=w2n a).
Proof.
intros ((Lo & Hi & Al) & Below & Tail) Low;change(w2n parent+280<=2965299200) in Hi.
assert(Room:w2n parent+280<=dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
intros f [<-|In].
- split;cbn [fst snd];intros i I.
+ assert(i<=192) by(cbn [gas_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
+ assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Tail f In);intros a [_ H];lia.
Qed.
End Qz4ea.

Module Qz4eb.
Import asm.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz46.
Import Qz1a6.
Import Qz46d Qz4d Qze5 Qzd8 Qz2b2.
Import Qz2f1 Qz4c Qz51 Qz63.

Import Qz4ea Qz70.
Definition outside_interval (lo size:N) (a:word 64):=w2n a<lo \/ lo+size<=w2n a.
Lemma consecutive_words_outside (ws:list(word_lab 64)) addr dom m m':
w2n addr+8*N.of_nat(List.length ws)<dimword 64 ->mem_stores addr ws dom m=Some m' ->
forall a,outside_interval(w2n addr)(8*N.of_nat(List.length ws))a ->m' a=m a.
Proof.
revert addr m;induction ws as [|v ws IH];intros addr m Room E a Out;cbn [mem_stores] in E;[injection E as <-;reflexivity|].
cbn [List.length] in Room,Out;rewrite Nat2N.inj_succ in Room,Out.
unfold mem_store in E;destruct(classical_dec _) in E;[|discriminate E].
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8) by(change(w2n(addr+n2w 8)%w=w2n addr+8);apply frame_slot_offset;lia).
rewrite(IH _ _ ltac:(rewrite Next;lia) E a);[rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [->|];[unfold outside_interval in Out;lia|reflexivity]|unfold outside_interval in *;rewrite Next;lia].
Qed.
Lemma bounded_store_effect {F} a e (s t:state 64 F) r dst size:
eval s a=Some(ValWord dst) ->w2n dst+size<dimword 64 ->
(forall v,eval s e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->
evaluate(Store a e,s)=(r,t) ->globals t=globals s /\
(forall x,outside_interval(w2n dst)size x ->memory t x=memory s x).
Proof.
intros A Room Width E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E;destruct(eval s e) as [v|] eqn:V in E;[|injection E as _ <-;auto].
cbn [ValWord] in E;destruct(mem_stores _ _ _ _) as [mem|] eqn:Write in E;injection E as _ <-;[|auto].
split;[reflexivity|intros x Out];apply(consecutive_words_outside (flatten v) dst (memaddrs s) (memory s) mem ltac:(pose proof(Width v V);lia) Write);unfold outside_interval in *;pose proof(Width v V);lia.
Qed.
Definition operand_region ev rec tail (base:word 64) count:=
w2n base+32*count<dimword 64 /\chain_footprint ((ev,rec)::tail) (outside_interval(w2n base)(32*count)).
Lemma stored_operand_chain {F} (s t:state 64 F) ev rec tail (base dst:word 64) count i a e r:
current_chain s ev rec tail ->operand_region ev rec tail base count ->
i<count ->w2n dst=w2n base+32*i ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Store a e,s)=(r,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros (Ev & Cur & Ch) (Room & Cells) Range Addr A Width E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) E) as (G & Write).
assert(Safe:forall x,outside_interval(w2n base)(32*count)x ->memory t x=memory s x) by(intros x H;apply Write;unfold outside_interval in *;lia).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|exact(total_footprint _ _ _ _ Cells Safe)].
exact(transport_spill_chain _ _ _ _ _ _ Ch (fun f I=>proj2(Cells f I)) Safe).
Qed.
End Qz4eb.

Module Qz4ec.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Definition common_slots:list N:=[0;16;120;128].
Lemma common_unmetered i:List.In i common_slots ->i<280 /\~List.In i gas_offsets.
Proof. intros [<-|[<-|[<-|[<-|[]]]]];split;cbn [gas_offsets List.In];intuition lia. Qed.
Definition pc_calls:=grant(strlit "pc_add")metered_arithmetic.
Lemma pc_calls_sound {F} ev rec tail cap:separated_records ev rec tail ->@cap_calls F ev rec tail cap pc_calls.
Proof.
intros Place f vs b ls sh s t r A L M Ch Run;unfold pc_calls,grant in A;destruct(decide _) as [<-|Other].
- assert(Fn:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(Q:cap_check metered_arithmetic [] common_slots (function_body guestFn_pc_add)=true) by(vm_compute;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>exact(cap_check_sound ev rec tail cap metered_arithmetic common_slots Place common_unmetered (metered_arithmetic_sound _ _ _ _ Place) _ [] Q st t r M (fun k In=>False_rect _ In) (cap_transport _ _ _ _ s st eq_refl Ch) Run) end.
- exact(metered_arithmetic_sound _ _ _ _ Place _ _ _ _ _ _ _ _ A L M Ch Run).
Qed.
Lemma returned_pop_chain {F} (s t:state 64 F) ev rec tail ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Run;destruct(gas_cell s ev 16) as [sp] eqn:Cell.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(stack_pop_frame s t ev sp ret (proj1 Ch) (frame_slot_read s ev 16 sp (proj1 Ch) D Cell) Run) as (G & _ & Writes).
exact(unmetered_slot s t ev rec tail 16 Ch Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) G Writes).
Qed.
Definition priced_suffix p:=match first_debit p with
|Some(exist _ (w,q) _)=>if cap_check pc_calls [] common_slots q then Some w else None|None=>None end.
Fixpoint paid_body (p:prog 64):option(word 64):=match p with
|DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then paid_body q else None
|Seq _ _=>priced_suffix p|_=>None end.
Theorem paid_body_sound {F} p w:paid_body p=Some w ->forall (s t:state 64 F) ev rec tail ret,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->current_chain t ev rec tail /\
chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Run;try discriminate Q.
- change(priced_suffix(Seq p1 p2)=Some w) in Q;unfold priced_suffix in Q.
destruct(first_debit(Seq p1 p2)) as [[[amount q] Shape]|] eqn:S in Q;[|discriminate Q].
destruct(cap_check pc_calls [] common_slots q) eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;destruct(literal_call_then_return _ _ _ _ _ q start fin ret (proj1 M) (literal_charge_lookup w) Run) as (val & paid & Pay & Rest).
lazymatch type of Pay with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Ce & Before);
destruct(charge_placed_chain st paid ev rec tail w val M Ce Place eq_refl Pay) as (Cp & Debit) end.
set(cap:=chain_weight paid ((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(cap_check_sound ev rec tail cap pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place) _ [] Check st fin _ (mapped_preserved _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (cap_transport _ _ _ _ paid st eq_refl (conj Cp (N.le_refl cap))) Rest) as (Cf & End) end.
unfold cap in End;split;[exact Cf|lia].
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then paid_body p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M) in L;rewrite(lookup_body _ _ _ _ _ _ _ _ stack_lookup L) in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & Initial);
destruct(returned_pop_chain st z ev rec tail _ M Cs Place Pop) as (Cz & After) end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(same_memory_chain z st _ _ _ eq_refl Cz) as (Ce & Enter);
destruct(IHp Q st u ev rec tail _ (mapped_preserved _ _ _ _ Pop M) Ce Place End) as (Cu & Paid) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Cf & Final);split;[exact Cf|lia] end.
Qed.
End Qz4ec.

Module Qz4ed.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Definition push_address:exp 64:=Op Add [gas_load(strlit "ev")8;Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)]].
Definition push_tail:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))=>p|_=>panLang.Skip end.
Definition push_increment:prog 64:=match push_tail with Seq _ p=>p|_=>panLang.Skip end.
Example push_tail_shape:push_tail=Seq(Store push_address (Var Local(strlit "v")))push_increment.
Proof. reflexivity. Qed.
Lemma push_slot_address {F} (s:state 64 F) base sp:
eval s (gas_load(strlit "ev")8)=Some(ValWord base) ->has_word s(strlit "sp")sp ->
eval s push_address=Some(ValWord(base+n2w(32*w2n sp))%w).
Proof.
intros B Sp.
assert(P:eval s(Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)])=Some(ValWord(sp*n2w 32)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Sp;reflexivity).
pose proof(Qzd8.sum_of_loads s _ _ _ _ B P) as Sum.
rewrite <-(n2w_w2n sp) in Sum at 1;rewrite word_mul_n2w,N.mul_comm in Sum;exact Sum.
Qed.
Theorem operand_push_tail {F} (s t:state 64 F) ev rec tail base count sp r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_region ev rec tail base count ->
has_word s(strlit "sp")sp ->w2n sp<count ->gas_cell s ev 8=panSem.Word base ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(r,t) ->current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Region Sp Less Base Width E.
assert(D:memaddrs s(ev+n2w 8)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
assert(A:=push_slot_address s base sp (frame_slot_read _ ev 8 base (proj1 Ch) D Base) Sp).
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp) by(apply frame_slot_offset;pose proof(proj1 Region);lia).
rewrite push_tail_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store push_address (Var Local(strlit "v")),s)) as [o u] eqn:Put.
destruct(stored_operand_chain s u ev rec tail base _ count (w2n sp) push_address (Var Local(strlit "v")) o Ch Region Less Addr A Width Put) as (Cu & W).
destruct o;[injection E as _ <-;split;[exact Cu|lia]|].
set(cap:=chain_weight s ((ev,rec)::tail)).
assert(Q:cap_check metered_arithmetic [] common_slots push_increment=true) by(vm_compute;reflexivity).
exact(cap_check_sound ev rec tail cap metered_arithmetic common_slots Place common_unmetered (metered_arithmetic_sound _ _ _ _ Place)
_ [] Q u t r (mapped_preserved _ _ _ _ Put M) (fun k In=>False_rect _ In) (conj Cu (N.eq_le_incl _ _ W)) E).
Qed.
End Qz4ed.

Module Qz4ee.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Definition grow_copy:prog 64:=Qz15f.copy_call (Var Local(strlit "ns")) (gas_load(strlit "ev")8)
(Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]).
Definition grow_install:prog 64:=Seq grow_copy (Seq(Store(gas_addr(strlit "ev")8)(Var Local(strlit "ns")))
(Store(gas_addr(strlit "ev")232)(Var Local(strlit "ncap")))).


Lemma low_operand_region ev rec tail base count:separated_records ev rec tail ->w2n base+32*count<=w2n rec ->
operand_region ev rec tail base count.
Proof.
intros Place Low;split;[pose proof(w2n_lt rec);lia|].
refine(footprint_implies _ _ _ _ (parent_cells_above _ _ _ _ Place (N.le_refl (w2n rec))));intros a A;right;lia.
Qed.
Lemma times_slot_bytes {F} (s:state 64 F) k w:has_word s k w ->
eval s(Panop Mul[Var Local k;panLang.Const(n2w 32)])=Some(ValWord(n2w(32*w2n w))).
Proof.
intros W;cbn [eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(w*n2w 32)%w)=Some(ValWord(n2w(32*w2n w)))).
rewrite <-(n2w_w2n w) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity.
Qed.
Theorem copy_operand_growth {F} (s t:state 64 F) ev rec tail ns sp capacity:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "ns")ns ->
has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n ns+32*w2n capacity<=w2n rec ->
evaluate(grow_install,s)=(None,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\
gas_cell t ev 8=panSem.Word ns /\gas_cell t ev 232=panSem.Word capacity /\locals t=locals s /\globals t=globals s.
Proof.
intros M Ch Place Ns Sp Cap Bigger Limit Low Run.
destruct(seq_done _ _ _ _ Run) as (u & Copy & Rest).
destruct(seq_done _ _ _ _ Rest) as (v & Base & Size).
pose proof(proj1(placed_basic _ _ _ Place)) as Room.
destruct(Qz15f.copy_call_range s u (Var Local(strlit "ns")) (gas_load(strlit "ev")8) (Panop Mul[Var Local(strlit "sp");panLang.Const(n2w 32)]) ns (32*w2n sp) (proj1 M) Ns (times_slot_bytes _ _ _ Sp)
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(pose proof(w2n_lt rec);lia) Copy) as (Loc & Around).
pose proof(globals_check_sound _ copy_globals_env grow_copy eq_refl s u _ (proj1 M) Copy) as G.
pose proof(parent_cells_above ev rec tail (w2n rec) Place (N.le_refl _)) as Cells.
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a A;apply Around;right;lia).
destruct Ch as (Ev & Cur & C).
assert(Cu:current_chain u ev rec tail).
{ split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact(transport_spill_chain _ _ _ _ _ _ C (fun f I=>proj2(Cells f I)) Keep)]]. }
pose proof(total_footprint s u _ _ Cells Keep) as W.
assert(Nu:has_word u(strlit "ns")ns) by(unfold has_word;rewrite Loc;exact Ns).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ ev 8 (proj1 Cu)) (Nu:eval u(Var Local(strlit "ns"))=Some(ValWord ns)) Base) as (_ & New & O1).
destruct(store_keeps_bindings _ _ _ _ Base) as (Lv & Gv).
destruct(unmetered_slot u v ev rec tail 8 Cu Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) Gv O1) as (Cv & W1).
assert(CapV:has_word v(strlit "ncap")capacity) by(unfold has_word;rewrite Lv,Loc;exact Cap).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 232 (proj1 Cv)) (CapV:eval v(Var Local(strlit "ncap"))=Some(ValWord capacity)) Size) as (_ & NewCap & O2).
destruct(store_keeps_bindings _ _ _ _ Size) as (Lt & Gt).
destruct(unmetered_slot v t ev rec tail 232 Cv Place ltac:(lia) ltac:(cbn [gas_offsets List.In];intuition lia) Gt O2) as (Ct & W2).
split;[exact Ct|split;[lia|split;[unfold gas_cell;rewrite O2;[exact New|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|split;[exact NewCap|split;congruence]]]].
Qed.
End Qz4ee.

Module Qz4ef.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Definition grow_alloc:prog 64:=DecCall(strlit "ns") One (strlit "scratch_alloc")
[Panop Mul[Var Local(strlit "ncap");panLang.Const(n2w 32)]] grow_install.
Lemma bind_done_state {F} key sh f es body (s t:state 64 F):
evaluate(DecCall key sh f es body,s)=(None,t) ->
exists vs b ls rt val u z,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\
evaluate(body,set_var key val(set_locals(locals s)u))=(None,z) /\ t=leave_local s z key.
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[o|] u] eqn:B;[destruct o|];try discriminate E.
destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(body,_)) as [r z] eqn:Run;injection E as -> <-.
exists vs,b,ls,rt,v,u,z;auto.
Qed.
Lemma restore_single (lc:fmap mlstring(panSem.v 64)) k v:
res_var (lc |+ (k,v)) (k,FLOOKUP lc k)=lc.
Proof. apply fmap_eq_flookup;intro x;rewrite FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE;repeat destruct(decide _);congruence. Qed.
Import Qz2b0.
Definition grown_operand {F} (s t:state 64 F) ev rec tail capacity:=
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\
gas_cell t ev 232=panSem.Word capacity /\locals t=locals s /\
exists ns,gas_cell t ev 8=panSem.Word ns /\operand_region ev rec tail ns (w2n capacity) /\w2n ns+32*w2n capacity<=w2n rec /\child_arena t rec.
Theorem allocate_operand_growth {F} (s t:state 64 F) ev rec tail sp capacity fp top:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
has_word s(strlit "sp")sp ->has_word s(strlit "ncap")capacity ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<w2n capacity ->w2n capacity<=1024 ->
evaluate(grow_alloc,s)=(None,t) ->grown_operand s t ev rec tail capacity.
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below Bigger Limit E.
destruct(bind_done_state _ _ _ _ _ s t E) as (vs & b & ls & rt & val & u & z & A & L & B & Install & ->).
pose proof(times_slot_bytes _ _ _ Cap) as Bytes.
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(bytes:=n2w(32*w2n capacity):word 64) in *.
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st) in B end.
destruct(scratch_sized_return bytes entry u val (proj1 M) eq_refl B) as (p & low & H & Fp & Lower & Fits & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in H;rewrite Hi in H;injection H as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Fp;rewrite Lo in Fp;injection Fp as <-.
set(ns:=scratch_base bytes top) in *;specialize(Fits Ordered).
assert(Sz:w2n bytes=32*w2n capacity) by(unfold bytes;rewrite w2n_n2w,N.mod_small;[reflexivity|change(32*w2n capacity<18446744073709551616);lia]).
assert(Low:w2n ns+32*w2n capacity<=w2n rec) by lia.
lazymatch type of Install with evaluate(_,?st)=_=>set(x:=st) in Install end.
assert(Map:mapped x) by exact(mapped_preserved _ _ _ _ B M).
destruct Ch as (Ev & Cur & C).
assert(Chx:current_chain x ev rec tail).
{ split;[change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev));rewrite G,FLOOKUP_UPDATE;exact Ev|split;[change(FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec));rewrite G,FLOOKUP_UPDATE;exact Cur|]].
apply(transport_spill_chain s x ev rec _ (fun _=>True) C);[intros f I i In;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a) Mem)]. }
assert(W:chain_weight x ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail)).
{ apply(total_footprint _ _ _ (fun _=>True));[intros f In;split;intros i J;exact Logic.I|intros a _;exact(f_equal(fun mem=>mem a) Mem)]. }
assert(K:has_word x(strlit "sp")sp /\has_word x(strlit "ncap")capacity) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(copy_operand_growth x z ev rec tail ns sp capacity Map Chx Place eq_refl (proj1 K) (proj2 K) Bigger Limit Low Install)
as (Cz & Wz & Base & Capacity & Loc & Gz).
lazymatch goal with |-grown_operand _ ?final _ _ _ _=>destruct(same_memory_chain z final _ _ _ eq_refl Cz) as (Cf & Wf) end.
split;[exact Cf|split;[lia|split;[exact Capacity|split]]].
- unfold leave_local;cbn [set_locals locals];rewrite Loc;apply restore_single.
- exists ns;split;[exact Base|split;[exact(low_operand_region _ _ _ _ _ Place Low)|split;[exact Low|]]].
exists fp,ns;change(globals(leave_local s z(strlit "ns"))) with (globals z);rewrite Gz;change(globals x) with (globals u);rewrite G,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia.
Qed.
End Qz4ef.

Module Qz4f0.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Lemma scalar_decl_result {F} k e b (s t:state 64 F) w r:
eval s e=Some(ValWord w) ->evaluate(Dec k One e b,s)=(r,t) ->
exists u,evaluate(b,set_var k(ValWord w)s)=(r,u) /\memory_globals t=memory_globals u.
Proof.
intros V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite V in E.
assert(S:bool_decide(One=shape_of(ValWord w))=true) by(apply bool_decide_spec;reflexivity);rewrite S in E.
destruct(evaluate(b,_)) as [o u] eqn:B;injection E as -> <-;exists u;auto.
Qed.
Theorem stack_push_with_room {F} (s t:state 64 F) ev rec tail base capacity sp r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_region ev rec tail base (w2n capacity) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
w2n sp<w2n capacity ->w2n capacity<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Room Limit Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M (proj1 Place));destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp r (frame_slot_read s ev 16 sp (proj1 Ch) (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity r (frame_slot_read x ev 232 capacity (proj1 Ch) (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true) by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite S in Body;cbn [ValWord word_cmp] in Body.
destruct(bool_decide(sp=n2w 1024)) eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity) in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
destruct(same_memory_chain s y ev rec tail eq_refl Ch) as (Cy & W).
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(operand_push_tail y v ev rec tail base (w2n capacity) sp r M Cy Place Bank S Room Base Wid Body) as (Cv & Bound).
destruct(same_memory_chain v t ev rec tail (eq_trans Last End) Cv) as (Ct & Eq);split;[exact Ct|lia].
Qed.
End Qz4f0.

Module Qz4f1.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Definition clamp_operand:prog 64:=If(Cmp Lower (panLang.Const(n2w 1024))(Var Local(strlit "ncap")))
(Assign Local(strlit "ncap")(panLang.Const(n2w 1024))) panLang.Skip.
Definition grow_body:prog 64:=Dec(strlit "ncap") One (Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)]) (Seq clamp_operand grow_alloc).
Definition increase_capacity (w:word 64):=N.min 1024 (2*w2n w).
Lemma clamp_result {F} (s t:state 64 F) size:has_word s(strlit "ncap")(n2w size) ->size<dimword 64 ->
evaluate(clamp_operand,s)=(None,t) ->
t=(if 1024<?size then set_var(strlit "ncap")(ValWord(n2w 1024))s else s).
Proof.
intros K Bound E;rewrite evaluate_eqn in E;cbn [clamp_operand evaluate_body eval] in E;rewrite K in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E;change(w2n(n2w 1024:word 64)) with 1024 in E;rewrite w2n_n2w,N.mod_small in E by exact Bound.
destruct(1024<?size) eqn:C in *.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval] in E;destruct(is_valid_value _ _ _ _) in E;[injection E as <-;reflexivity|discriminate E].
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;reflexivity.
Qed.
Lemma grow_body_result {F} (s t:state 64 F) ev rec tail sp cap fp top:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
evaluate(grow_body,s)=(None,t) ->grown_operand s t ev rec tail (n2w(increase_capacity cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo O Below At Range E.
set(size:=2*w2n cap).
assert(Fit:size<dimword 64) by(unfold size;change(dimword 64) with 18446744073709551616;lia).
assert(Double:eval s(Panop Mul [Var Local(strlit "cap");panLang.Const(n2w 2)])=Some(ValWord(n2w size))).
{ cbn [eval extra.OPT_MMAP];rewrite Cap;change(Some(ValWord(cap*n2w 2)%w)=Some(ValWord(n2w size)));rewrite <-(n2w_w2n cap) at 1;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
rewrite evaluate_eqn in E;cbn [grow_body evaluate_body] in E;rewrite Double in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w size:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
set(x:=set_var(strlit "ncap")(ValWord(n2w size))s).
change(match evaluate(Seq clamp_operand grow_alloc,x) with (o,u)=>(o,leave_local s u (strlit "ncap")) end=(None,t)) in E.
destruct(evaluate(Seq clamp_operand grow_alloc,x)) as [r u] eqn:B in E;injection E as -> <-.
destruct(seq_done _ _ _ _ B) as (y & Clamp & Alloc).
pose proof(clamp_result x y size eq_refl Fit Clamp) as Y.
set(n:=increase_capacity cap).
assert(Ncap:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold n,increase_capacity;change(dimword 64) with 18446744073709551616;lia]).
assert(Env:memory_globals y=memory_globals s /\ mapped y /\locals y=locals s |+ (strlit "ncap",ValWord(n2w n))).
{ rewrite Y;unfold n,increase_capacity;fold size;destruct(N.ltb_spec 1024 size) as [Big|Small].
- rewrite N.min_l by lia;split;[reflexivity|split;[exact M|]];unfold x;cbn [set_var set_locals locals];apply fmap_eq_flookup;intro k;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite N.min_r by lia;auto. }
destruct Env as (Eq & My & Loc);pose proof(f_equal snd Eq) as G;change(globals y=globals s) in G.
destruct(same_memory_chain s y _ _ _ Eq Ch) as (Cy & W).
assert(Keys:has_word y(strlit "sp")sp /\has_word y(strlit "ncap")(n2w n)) by(unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;auto).
destruct(allocate_operand_growth y u ev rec tail sp (n2w n) fp top My Cy Place (proj1 Keys) (proj2 Keys)
ltac:(rewrite G;exact Hi) ltac:(rewrite G;exact Lo) O Below ltac:(rewrite Ncap;unfold n,increase_capacity;lia) ltac:(rewrite Ncap;apply N.le_min_l) Alloc)
as (Cu & Wu & New & Lu & Base).
lazymatch goal with |-grown_operand _ ?final _ _ _ _=>destruct(same_memory_chain u final _ _ _ eq_refl Cu) as (Cf & Wf) end.
split;[exact Cf|split;[lia|split;[exact New|split;[|exact Base]]]].
unfold leave_local;cbn [set_locals locals];rewrite Lu,Loc;apply restore_single.
Qed.
End Qz4f1.

Module Qz4f2.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Definition push_address:exp 64:=Op Add [gas_load(strlit "ev")8;Panop Mul [Var Local(strlit "sp");panLang.Const(n2w 32)]].
Import Qz4ed.
Theorem push_tail_updates_height {F} (s t:state 64 F) ev base sp cap ret:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 232=panSem.Word cap ->has_word s(strlit "sp")sp ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<w2n cap ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(push_tail,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Frame Ev B C Sp Gap Space Width R.
assert(Valid:memaddrs s(ev+n2w 8)%w) by(apply(scalar_frame_access _ _ _ M Frame);vm_compute;congruence).
assert(D:=push_slot_address s base sp (frame_slot_read _ ev 8 base Ev Valid B) Sp).
pose proof(w2n_lt ev) as EV.
assert(Addr:w2n(base+n2w(32*w2n sp))%w=w2n base+32*w2n sp) by(apply frame_slot_offset;lia).
rewrite push_tail_shape in R;destruct(return_after_store _ _ _ _ _ _ R) as (u & Put & Rest).
destruct(bounded_store_effect push_address (Var Local(strlit "v")) s u None _ 32 D ltac:(lia) ltac:(intros v V;pose proof(Width v V);lia) Put) as [Gu Keep].
destruct(store_keeps_bindings _ _ _ _ Put) as [Lu _].
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Gu;exact Ev).
assert(Su:has_word u(strlit "sp")sp) by(unfold has_word;rewrite Lu;exact Sp).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & Write & End).
assert(Plus:eval u(Op Add [Var Local(strlit "sp");panLang.Const(n2w 1)])=Some(ValWord(sp+n2w 1)%w)) by(apply increment_eval;exact Su).
destruct(stored_word u z _ _ _ _ (gas_address_eval u _ ev 16 Eu) Plus Write) as (_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Write) as (_ & Gz).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Room:w2n ev+280<=dimword 64) by(destruct Frame as (_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
split;[exact(eq_trans Gz Gu)|split;[|split;[|exact Cell]]].
all:unfold gas_cell;change(memory (empty_locals z)) with (memory z);rewrite Other;[rewrite Keep|];try assumption;
try solve[intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];
right;rewrite Addr;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz4f2.

Module Qz4f3.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Definition stack_growth_test:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq test _))=>test|_=>panLang.Skip end.
Definition after_growth:prog 64:=match function_body guestFn_stack_push with Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Lemma growth_test_normal {F} (s t:state 64 F) sp cap r:
has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->
w2n sp=w2n cap ->w2n cap<1024 ->evaluate(stack_growth_test,s)=(r,t) ->
evaluate(grow_body,s)=(r,t).
Proof.
intros S C At Small E;rewrite evaluate_eqn in E;cbn [stack_growth_test function_body guestFn_stack_push body evaluate_body eval] in E;rewrite S,C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,At,N.ltb_irrefl in E;cbn [negb] in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
change(w2n(n2w 1024:word 64)) with 1024 in E;apply N.ltb_lt in Small;rewrite Small in E;cbn [negb] in E.
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.
Lemma below_limit_tail {F} (s t:state 64 F) sp r:
has_word s(strlit "sp")sp ->w2n sp<1024 ->evaluate(after_growth,s)=(r,t) ->evaluate(push_tail,s)=(r,t).
Proof.
intros S Small E;rewrite evaluate_eqn in E;cbn [after_growth function_body guestFn_stack_push body evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite S in E;cbn [ValWord word_cmp] in E.
destruct(bool_decide(sp=n2w 1024)) eqn:Eq in E.
{ apply bool_decide_spec in Eq;subst sp;change(1024<1024) in Small;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.
Import Qz4f2 Qz2b0.
Theorem growing_stack_push_layout {F} (s t:state 64 F) ev rec tail sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail) /\
exists base,operand_region ev rec tail base (increase_capacity cap) /\w2n base+32*increase_capacity cap<=w2n ev /\child_arena t rec /\
gas_cell t ev 8=panSem.Word base /\gas_cell t ev 16=panSem.Word(sp+n2w 1)%w /\gas_cell t ev 232=panSem.Word(n2w(increase_capacity cap)).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M (proj1 Place));destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp (proj1 Ch) (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap (proj1 Ch) (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return ret),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;pose proof(growth_test_normal y v sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test) as R.
exfalso;exact(falls_through_sound grow_body eq_refl y v _ R). }
rename Body into After.
destruct(same_memory_chain s y _ _ _ eq_refl Ch) as (Cy & W).
destruct(grow_body_result y mid ev rec tail sp cap fp top M Cy Place (proj1 K) (proj2 K) Hi Lo Ordered Below At Range (growth_test_normal y mid sp cap _ (proj1 K) (proj2 K) At (proj2 Range) Test)) as (Cm & WM & New & Loc & ns & Base & Bank & BelowRec & Arena).
assert(Sm:has_word mid(strlit "sp")sp) by(unfold has_word;rewrite Loc;apply K).
pose proof(below_limit_tail mid v sp _ Sm ltac:(lia) After) as Tail.
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64) with 18446744073709551616;lia]. }
assert(Wid:forall z,FLOOKUP(locals mid)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);rewrite Loc in V;unfold y,x in V;cbn [set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(operand_push_tail mid v ev rec tail ns _ sp _ (mapped_preserved _ _ _ _ Test (M:mapped y)) Cm Place Bank Sm ltac:(rewrite Sz;unfold increase_capacity;lia) Base Wid Tail) as (Cv & Bound).
assert(Gap:w2n ns+32*w2n(n2w(increase_capacity cap):word 64)<=w2n ev) by(destruct Place as (_ & RR & _);lia).
destruct(push_tail_updates_height mid v ev ns sp (n2w(increase_capacity cap)) ret (mapped_preserved _ _ _ _ Test (M:mapped y))
(proj1 Place) (proj1 Cm) Base New Sm Gap ltac:(rewrite Sz;unfold increase_capacity;lia) Wid Tail) as (Gv & Bv & Capv & Height).
pose proof(eq_trans Last End) as Mt;injection Mt as Mem Gl.
destruct(same_memory_chain v t _ _ _ (eq_trans Last End) Cv) as (Ct & Eq);split;[exact Ct|split;[lia|]].
exists ns;rewrite Sz in Bank,Gap;split;[exact Bank|split;[exact Gap|split;[unfold child_arena in *;rewrite Gl,Gv;exact Arena|]]].
unfold gas_cell in *;rewrite Mem;auto.
Qed.
Theorem growing_stack_push {F} (s t:state 64 F) ev rec tail sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp=w2n cap ->0<w2n cap<1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E.
destruct(growing_stack_push_layout s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below At Range Width E) as (Ct & Bound & _);auto.
Qed.
End Qz4f3.

Module Qz4f4.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0.
Theorem full_stack_exit {F} (s t:state 64 F) ev sp capacity r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word capacity ->
1024<=w2n capacity ->w2n capacity<=w2n sp ->evaluate(function_body guestFn_stack_push,s)=(r,t) ->
(r=Some(Exception(strlit "EvmErr")(ValWord(n2w 3))) \/r=Some Error) /\memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Sp Cap Limit Full E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp r (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u capacity r (frame_slot_read x ev 232 capacity Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord capacity)x) in Body.
assert(S:has_word y(strlit "sp")sp /\has_word y(strlit "cap")capacity) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as (S & C).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
rewrite S,C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=false) by(apply N.ltb_ge;exact Full);rewrite L in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Seq _ _)) in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body eval] in Body;rewrite C in Body;cbn [ValWord word_cmp] in Body;rewrite word_lo_w2n in Body.
change(w2n(n2w 1024:word 64)) with 1024 in Body.
assert(K:(w2n capacity<?1024)=false) by(apply N.ltb_ge;exact Limit);rewrite K in Body;cbn [negb] in Body.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Raise _ _)) in Body;cbn [evaluate_body eval] in Body.
destruct(FLOOKUP _ _) in Body;[destruct(_ && _)%bool in Body|];injection Body as <- <-;split;[auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)|auto|exact(eq_trans Last End)].
Qed.
End Qz4f4.

Module Qz4f5.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f3 Qz4f4.
Theorem returning_stack_push {F} (s t:state 64 F) ev rec tail base sp cap fp top ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_region ev rec tail base (w2n cap) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width E.
destruct (N.lt_ge_cases (w2n sp) (w2n cap)) as [Room|Full].
- exact(stack_push_with_room s t ev rec tail base cap sp _ M Ch Place Bank Base Sp Cap Room (proj2 Range) Width E).
- destruct (N.lt_ge_cases (w2n cap) 1024) as [Grow|Limit].
+ exact(growing_stack_push s t ev rec tail sp cap fp top ret M Ch Place Sp Cap Hi Lo Ordered Below ltac:(lia) ltac:(lia) Width E).
+ destruct(full_stack_exit s t ev sp cap _ M (proj1 Place) (proj1 Ch) Sp Cap Limit Full E) as ([H|H] & _);discriminate H.
Qed.
End Qz4f5.

Module Qz4f6.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz480 Qz45.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Avoid.
Variable tag:mlstring.
Variable calls:funname->bool.
Fixpoint avoids_exception (p:prog 64):bool:=
match p with
|Seq x y|If _ x y=>avoids_exception x && avoids_exception y
|Dec _ _ _ q=>avoids_exception q
|DecCall _ _ f _ q=>calls f && avoids_exception q
|Call (Some(None,None)) f _=>calls f
|Raise label _=>bool_decide(label<>tag)
|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Definition excludes_tag {F} p:=forall(s t:state 64 F) err,code s=guest_table ->
evaluate(p,s)<>(Some(Exception tag err),t).
Hypothesis contracts:forall {F} f (vs:list(panSem.v 64)) b ls rt,calls f=true ->
lookup_code guest_table f vs=Some(b,(ls,rt)) ->@excludes_tag F b.
Lemma avoids_exception_sound {F} p:avoids_exception p=true ->@excludes_tag F p.
Proof.
induction p;cbn [avoids_exception];intros Q st t err C E;
try solve[exact(nonthrowing_loop_sound (_,st) Q tag err t E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_)) as [r u] eqn:R;injection E as -> _;eapply (IHp Q);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as [A B];destruct(evaluate(p1,st)) as [[res|] u] eqn:R.
+ injection E as -> <-;exact(IHp1 A _ _ _ C R).
+ exact(IHp2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) C) E).
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 B _ _ _ C E)].
- destruct o as [[[[k name]|] [h|]]|];try discriminate Q.
destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
+ destruct(negb _);discriminate E.
+ injection E as -> -> <-;eapply (contracts _ _ _ _ _ Q L);[|exact R];exact C.
- apply Bool.andb_true_iff in Q as [A B];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_)) as [[res|] u] eqn:R;[destruct res|];try discriminate E.
+ destruct(_ && _)%bool;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> _;eapply (IHp B);[|exact T];exact(eq_trans(evaluate_code_invariant _ _ _ _ R) C).
+ injection E as -> -> <-;eapply (contracts _ _ _ _ _ A L);[|exact R];exact C.
- case_evals E;repeat match type of E with context [match ?v with Some _ => _ | None => _ end]=>destruct v;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
- apply bool_decide_spec in Q;destruct(FLOOKUP _ _),(eval st e);try discriminate E;destruct(_ && _)%bool;[injection E as Eq _ _;contradiction|discriminate E].
- case_evals E;unfold sh_mem_store in E;repeat match type of E with context[if ?b then _ else _]=>destruct b;try discriminate E end;destruct(ffi.call_FFI _ _ _ _);discriminate E.
Qed.
End Avoid.
End Qz4f6.

Module Qz4f7.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import Qz5 Qz3 Qz480 Qz45.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz4f6 Qz4f1 Qz4a.
Lemma trap_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_trap_with).
Proof.
apply(avoids_exception_sound _ (fun _=>false));[intros F0 f vs b ls rt H L;discriminate H|vm_compute;reflexivity].
Qed.
Lemma scratch_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F (function_body guestFn_scratch_alloc).
Proof.
apply(avoids_exception_sound _ (fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply trap_excludes_evm|discriminate L].
- vm_compute;reflexivity.
Qed.
Theorem growth_excludes_evm {F}:@excludes_tag (strlit "EvmErr") F grow_body.
Proof.
apply(avoids_exception_sound _ (fun f=>(bool_decide(f=strlit "scratch_alloc") || bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as [A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+ rewrite scratch_lookup_sized in L;destruct(_ && _)%bool in L;[injection L as <- _ _;apply scratch_excludes_evm|discriminate L].
+ rewrite(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t err _;exact(memcpy_never_throws s t _ err).
- vm_compute;reflexivity.
Qed.
End Qz4f7.

Module Qz4f8.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f3 Qz4f7 Qz480 Qz4f4.
Lemma room_growth_skipped {F} (s:state 64 F) sp cap:
has_word s(strlit "sp")sp ->has_word s(strlit "cap")cap ->w2n sp<w2n cap ->
evaluate(stack_growth_test,s)=(None,s).
Proof.
intros S C Room;rewrite evaluate_eqn;cbn [stack_growth_test function_body guestFn_stack_push body evaluate_body eval];rewrite S,C;cbn [ValWord word_cmp];rewrite word_lo_w2n;apply N.ltb_lt in Room;rewrite Room;cbn [negb].
change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false;cbn iota;rewrite(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Theorem caught_stack_push {F} (s t:state 64 F) ev sp cap err:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->w2n cap<=1024 ->
evaluate(function_body guestFn_stack_push,s)=(Some(Exception(strlit "EvmErr")err),t) ->
w2n sp=1024 /\ err=ValWord(n2w 3) /\ memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Sp Cap Height Limit E.
destruct(N.eq_dec(w2n sp)1024) as [Full|Below].
{ destruct(full_stack_exit s t ev sp cap _ M Frame Ev Sp Cap ltac:(lia) ltac:(lia) E) as ([H|H] & Mem);[injection H as ->;auto|discriminate H]. }
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w) by(intros i In;apply(scalar_frame_access _ _ _ M Frame);destruct In as [<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E) as (u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s) in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B) as (v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x) in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap) by(unfold y,x,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(Exception(strlit "EvmErr")err),v)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(stack_growth_test,y)) as [[out|] mid] eqn:Test.
{ injection Body as -> ->;destruct(N.lt_ge_cases(w2n sp)(w2n cap)) as [Room|At].
- rewrite(room_growth_skipped y sp cap (proj1 K) (proj2 K) Room) in Test;discriminate Test.
- exfalso;exact(growth_excludes_evm y v err (proj1 M) (growth_test_normal y v sp cap _ (proj1 K) (proj2 K) ltac:(lia) ltac:(lia) Test)). }
assert(Sm:has_word mid(strlit "sp")sp).
{ unfold has_word;rewrite(framed_sound (strlit "sp") stack_growth_test eq_refl y mid None Test I);apply K. }
exfalso;exact(nonthrowing_loop_sound (push_tail,mid) eq_refl _ err v (below_limit_tail mid v sp _ Sm ltac:(lia) Body)).
Qed.
End Qz4f8.

Module Qz4f9.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz126 Qz152.
Import Qz4ec Qz46d Qz51 Qz52 Qz2cb.
Lemma exceptional_binding {F} k sh f es q b ls rt (s t:state 64 F) vs tag err:
extra.OPT_MMAP(eval s)es=Some vs ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->
evaluate(DecCall k sh f es q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\memory_globals t=memory_globals u) \/
(exists v u z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_var k v(set_locals(locals s)u))=(Some(Exception tag err),z) /\memory_globals t=memory_globals z).
Proof.
intros A L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:Run;[destruct res|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as [r z] eqn:Body;injection E as -> <-.
right;exists v,u,z;auto.
- injection E as -> -> <-;left;exists u;auto.
Qed.
Lemma exceptional_literal_prefix {F} f w b ls rt q (s t:state 64 F) tag err:
lookup_code(code s)f [ValWord w]=Some(b,(ls,rt)) ->
evaluate(charge_first f w q,s)=(Some(Exception tag err),t) ->
(exists u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag err),u) /\memory_globals t=memory_globals u) \/
(exists v u,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(q,set_locals(locals s)u)=(Some(Exception tag err),t)).
Proof.
intros L E;rewrite evaluate_eqn in E;cbn [charge_first evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP eval option.OPTION_BIND] in E.
rewrite L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:B;[destruct res|];try discriminate E.
- destruct(negb _) in E;[discriminate E|right;exists v,u;auto].
- injection E as -> -> <-;left;exists u;auto.
Qed.
End Qz4f9.

Module Qz4fa.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz126 Qz152.
Import Qz4ec Qz46d Qz51 Qz52 Qz2cb.
Lemma pop_exception_memory {F} (s t:state 64 F) tag err:
code s=guest_table ->evaluate(function_body guestFn_stack_pop,s)=(Some(Exception tag err),t) ->memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [function_body guestFn_stack_pop body evaluate_body] in E.
destruct(eval s _) as [v|] in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st) in E;destruct(evaluate(p,entry)) as [o u] eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry)) as [[res|] v1] eqn:Guard in Run;
[injection Run as -> <-;exact(read_only_sound _ no_reads_sound guard eq_refl entry v1 _ C Guard)|] end.
exfalso;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run.
cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>destruct(evaluate(Store a e,st)) as [[res|] v2] eqn:Put in Run;
[injection Run as -> <-;exact(store_no_exception a e st _ _ _ Put)|] end.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(_<=?_) in Run|];discriminate Run.
Qed.
Lemma pop_keeps_runnable {F} (s t:state 64 F) ev rec tail ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->runnable_bit t ev rec=runnable_bit s ev rec.
Proof.
intros M Ch Place Run;destruct(gas_cell s ev 16) as [sp] eqn:R.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(stack_pop_frame s t ev sp ret (proj1 Ch) (frame_slot_read _ ev 16 sp (proj1 Ch) D R) Run) as (_ & _ & Keep).
destruct(placed_basic _ _ _ Place) as (Room & Head & _).
unfold runnable_bit,cell_nat,gas_cell.
rewrite (Keep (rec+n2w 32)%w (separated_live_slot ev _ 16 (Head 32 ltac:(cbv [record_offsets List.In];tauto)) Room ltac:(lia))).
rewrite (Keep (ev+n2w 104)%w);[reflexivity|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
End Qz4fa.

Module Qz4fb.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4ec Qz4f9 Qz4fa.
Definition failure_bound {F} (s t:state 64 F) ev rec tail:=
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+runnable_bit s ev rec<=chain_weight s ((ev,rec)::tail)+runnable_bit t ev rec.
Lemma failure_same {F} (s t:state 64 F) ev rec tail:memory_globals t=memory_globals s ->current_chain s ev rec tail ->failure_bound s t ev rec tail.
Proof.
intros Eq Ch;destruct(same_memory_chain _ _ _ _ _ Eq Ch) as (Ct & W).
pose proof(f_equal fst Eq) as Mem;change(memory t=memory s) in Mem.
assert(Bit:runnable_bit t ev rec=runnable_bit s ev rec) by(unfold runnable_bit,cell_nat,gas_cell;rewrite Mem;reflexivity).
split;[exact Ct|lia].
Qed.
Lemma paid_throw_sound {F} p w:paid_body p=Some w ->0<w2n w ->forall(s t:state 64 F) ev rec tail tag err,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
evaluate(p,s)=(Some(Exception tag err),t) ->failure_bound s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail tag err M Ch Place Run;try discriminate Q.
- change(priced_suffix(Seq p1 p2)=Some w) in Q;unfold priced_suffix in Q.
destruct(first_debit(Seq p1 p2)) as [[[amount q] Shape]|] eqn:S in Q;[|discriminate Q].
destruct(cap_check pc_calls [] common_slots q) eqn:Check in Q;[injection Q as ->|discriminate Q].
rewrite Shape in Run;assert(L:=literal_charge_lookup w);rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ start fin tag err L Run) as [(u & Failed & End)|(v & u & Pay & Rest)].
+ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(charge_exception_unchanged st u tag err (proj1 M) Failed) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pay with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(charge_placed_chain st u ev rec tail w v M Cs Place eq_refl Pay) as (Cu & Debit) end.
set(cap:=chain_weight u ((ev,rec)::tail)).
lazymatch type of Rest with evaluate(_,?st)=_=>destruct(cap_check_sound ev rec tail cap pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place) _ [] Check st fin _ (mapped_preserved _ _ _ _ Pay M)
(fun k In=>False_rect _ In) (cap_transport _ _ _ _ u st eq_refl (conj Cu (N.le_refl cap))) Rest) as (Cf & End) end.
unfold cap in End;assert(B:runnable_bit start ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia).
split;[exact Cf|lia].
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then paid_body p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(function_body guestFn_stack_pop,(FEMPTY,pop_decl))).
{ unfold lookup_code;rewrite(proj1 M),stack_lookup;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(exceptional_binding _ _ _ [] _ _ _ _ start fin [] tag err eq_refl L Run) as [(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(pop_exception_memory st u tag err (proj1 M) Bad) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(returned_pop_chain st u ev rec tail v M Cs Place Pop) as (Cu & EqW);
pose proof(pop_keeps_runnable st u ev rec tail v M Cs Place Pop) as Bit;
change(runnable_bit st ev rec) with (runnable_bit start ev rec) in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain u st _ _ _ eq_refl Cu) as (Ce & Enter);
destruct(IHp Q Pos st z ev rec tail tag err (mapped_preserved _ _ _ _ Pop M) Ce Place Body) as (Cz & Paid);
change(runnable_bit st ev rec) with (runnable_bit u ev rec) in Paid end.
destruct(failure_same z fin ev rec tail End Cz) as (Cf & Final).
split;[exact Cf|lia].
Qed.
End Qz4fb.

Module Qz4fc.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz46 Qz2af Qz4c Qzdb.
Import Qz180 Qz196 Qzd7.
Import Qz2b2.
Section KeptOffset.
Variable i:N.
Definition release_slot (e a:word 64):= w2n e+280<=dimword 64 /\ i<280 /\ a=(e+n2w i)%w.
Lemma slot_above e a:release_slot e a ->w2n e<=w2n a.
Proof. intros (Room & Small & ->);rewrite frame_slot_offset by lia;lia. Qed.
Definition tail_keeps_marks {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma mark_field_tail {F} keys off rhs p: (w2n off<280 /\w2n off<>i) ->scalar_field keys rhs ->@tail_keeps_marks F keys p ->
@tail_keeps_marks F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;destruct Sep as (Room & Small & ->);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;subst off;destruct Off as [_ Diff];apply Diff;rewrite w2n_n2w;apply N.mod_small;lia.
Qed.

Lemma returned_mark_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@tail_keeps_marks F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->release_slot e a ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty (slot_above _ _ Sep) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_keeps_marks F (k::keys) p ->@tail_keeps_marks F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_mark_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_keeps_marks F (k::keys) p ->@tail_keeps_marks F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_mark_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition operand_offset:=i=8 \/ i=16 \/ i=232 \/ i=128.
Theorem frame_tail_keeps_operand {F}:operand_offset ->@tail_keeps_marks F [strlit "msg"] after_bitmap.
Proof.
unfold operand_offset;intro Protected.
apply(bind_mark_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@list_effect F)).
do 3 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@table_effect F)).
do 3 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
apply(bind_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto|].
apply(assign_mark_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4 (apply mark_field_tail;[split;[vm_compute;reflexivity|destruct Protected as [->|[->|[->| ->]]];vm_compute;discriminate]|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End KeptOffset.
End Qz4fc.

Module Qz4fd.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz17.
Import Qz2aa.
Import Qz2e6 Qz4fc.
Theorem header_operand_context {F} (s t:state 64 F) e msg sm fm ret:
code s=guest_table ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "mem_mark")fm ->gas_cell s e 208=panSem.Word sm ->w2n e+280<=dimword 64 ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
exists u last,gas_cell u e 208=panSem.Word sm /\gas_cell u e 224=panSem.Word fm /\
(forall i,operand_offset i ->gas_cell u e i=gas_cell s e i) /\(mapped s ->mapped u) /\has_word u(strlit "e") e /\has_word u(strlit "msg")msg /\header_arena_change s u /\
(forall addr,(w2n addr<w2n e \/w2n e+280<=w2n addr) ->memory u addr=memory s addr) /\
t=leave_local s last(strlit "mem") /\evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Stack Bounds E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
apply ordered_frame_mem_return in Call;[|exact C];destruct Call as (p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "mem") p)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct(return_after_store _ _ _ _ _ _ Body) as (v & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
destruct(stored_word entry v _ (local_arg "mem_mark") _ fm (increment_eval _ _ _ (n2w 224) De0) Mk Put) as (_ & W224 & Ov).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") p) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct (header_setup_store 24 (local_arg "mem") _ _ _ e p ret Dev Pv T1) as (w & Lw & Gw & Ow & T2).
assert (Dew:has_word w (strlit "e") e) by (unfold has_word;rewrite Lw;exact Dev).
destruct (header_setup_store 40 (panLang.Const(n2w 1024)) _ _ _ e (n2w 1024) ret Dew eq_refl T2) as (y & Ly & Gy & Oy & T3).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
change(evaluate(copied_header,y)=(Some(panSem.Return ret),last)) in T3;rewrite actual_header_copies in T3.
destruct(message_copies_run header_offsets after_header y last e msg ret DeY SrY T3) as (u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i) by(intros;apply frame_slot_offset;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n) in Eq;rewrite !Off in Eq by lia;lia).
assert(C208:gas_cell y e 208=panSem.Word sm).
{ unfold gas_cell in *;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z (e+n2w 208)%w=panSem.Word sm);rewrite M;exact Stack. }
assert(C224:gas_cell y e 224=panSem.Word fm).
{ unfold gas_cell;rewrite Oy,Ow by(apply DistinctSlots;lia);exact W224. }
assert(K:forall j,j=208 \/j=224 \/operand_offset j ->memory u(e+n2w j)%w=memory y(e+n2w j)%w).
{ intros j J;unfold operand_offset in J;rewrite Mu;apply copies_keep_other;intros d i In.
cbn [header_offsets List.In] in In;destruct In as [H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change(code last=code s) in Ct;change(memaddrs last=memaddrs s) in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail) as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Ld;split;congruence. }
assert(Change:header_arena_change s u) by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) ->memory u a=memory s a).
{ intros a Outside;assert(Diff:forall n,n<=224 ->a<>(e+n2w n)%w) by(intros n Lim Eq;subst a;rewrite Off in Outside by lia;lia).
rewrite Mu,copies_keep_other.
- rewrite Oy,Ow,Ov by(apply Diff;lia);exact(f_equal(fun m=>m a) M).
- intros d i In;cbn [header_offsets List.In] in In;destruct In as [H|[H|[H|[H|[]]]]];injection H as <- <-;apply Diff;lia. }
exists u,last;repeat first[assumption|split];try solve[unfold has_word;rewrite Lu;assumption].
- unfold gas_cell;rewrite K by auto;exact C208.
- unfold gas_cell;rewrite K by auto;exact C224.
- intros i In;unfold gas_cell;rewrite K by auto;unfold operand_offset in In;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);exact(f_equal(fun m=>m (e+n2w i)%w) M).
Qed.
End Qz4fd.

Module Qz4fe.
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
Import Qz3 Qz5 Qz1 Qz63 Qz49 Qz2a6 Qz2ad Qz2ae Qz17 Qz70 Qz51 Qz52 Qz31 Qz96 Qz7f Qze5 Qz4d Qz199 Qz2a7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2af.
Definition retains_scratch_ceiling {F} p:=forall (s t:state 64 F) fp ceiling ret,
mapped s ->scratch_below s fp ceiling ->evaluate(p,s)=(Some(panSem.Return ret),t) ->scratch_below t fp ceiling.
Lemma store_scratch_tail {F} a v p:@retains_scratch_ceiling F p ->@retains_scratch_ceiling F (Seq(Store a v)p).
Proof.
intros Safe s t fp ceiling ret M A Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Tail).
destruct(store_keeps_bindings _ _ _ _ Put) as [_ G];apply(Safe u t fp ceiling ret (mapped_preserved _ _ _ _ Put M));[unfold scratch_below;rewrite G;exact A|exact Tail].
Qed.
Lemma bind_scratch_tail {F} key shape f args p:@child_callee_safe F f args ->@retains_scratch_ceiling F p ->
@retains_scratch_ceiling F (DecCall key shape f args p).
Proof.
intros Call Safe s t fp ceiling ret M A Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct(Call s u vs pc ls sh fp ceiling ceiling v M A (N.le_refl _) V L B) as [Au _].
lazymatch type of Tail with evaluate(_,?st)=_=>exact(Safe st last fp ceiling ret (mapped_preserved _ _ _ _ B M) Au Tail) end.
Qed.
Lemma counted_scratch_tail {F} k args tail : @retains_scratch_ceiling F tail ->
@retains_scratch_ceiling F (Seq (Call (Some(Some(Local,k),None)) (strlit "htab_count") args) tail).
Proof.
intros Safe s t fp e ret M A Run.
set (p:=Call (Some(Some(Local,k),None)) (strlit "htab_count") args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(p,s)) as [[ex|] u] eqn:Call.
{ injection Run as -> ->;exfalso;exact (frame_statement_exit p eq_refl _ _ _ Call). }
assert (Eq:memory_globals u=memory_globals s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn [evaluate_body] in Call.
destruct (extra.OPT_MMAP _ _) as [vs|] in Call;try discriminate Call;destruct (lookup_code _ _ _) as [[b [ls sh]]|] eqn:L in Call;try discriminate Call.
destruct (clock s=?0) in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct (evaluate(b,_)) as [[res|] z] eqn:Body in Call;[destruct res|];try discriminate Call.
destruct (negb _) in Call;try discriminate Call;destruct (is_valid_value _ _ _ _) in Call;try discriminate Call;injection Call as <-.
rewrite (proj1 M) in L;exact (read_grant_sound _ _ (@no_reads_sound F) _ count_checked _ _ _ _ L _ _ _ (proj1 M:code (set_locals ls (dec_clock s))=guest_table) Body). }
pose proof (f_equal snd Eq) as G;change (globals u=globals s) in G.
assert (Au:scratch_below u fp e) by (unfold scratch_below;rewrite G;exact A).
exact(Safe u t fp e ret (mapped_preserved _ _ _ _ Call M) Au Run).
Qed.
Theorem bitmap_tail_retains_ceiling {F}:@retains_scratch_ceiling F after_bitmap.
Proof.
apply(bind_scratch_tail _ _ _ _ _ (@child_list_safe F));do 3 apply store_scratch_tail.
apply(bind_scratch_tail _ _ _ _ _ (@child_table_safe F));do 3 apply store_scratch_tail.
apply(bind_scratch_tail _ _ _ _ _ (@count_call_safe F _));apply store_scratch_tail;apply counted_scratch_tail;do 4 apply store_scratch_tail.
intros s t fp ceiling ret M A R;apply return_local_state in R;subst;exact A.
Qed.
End Qz4fe.

Module Qz4ff.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz3 Qz5 Qz1 Qz17 Qz1b9 Qz1ba Qz2a9 Qz2ab Qz131 Qz2ac Qza8 Qz63 Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scan_return_length {F}(s t:state 64 F) len pc r:mapped s ->has_word s(strlit "pc")pc ->has_word s(strlit "n")len ->
evaluate(jd_loop,s)=(r,t) ->(r=None \/ exists v,r=Some(panSem.Return v)) ->
r=None /\w2n len<=w2n pc+33*jd_rank s.
Proof.
remember(jd_rank s)as rank eqn:R;revert s pc R.
induction rank as[k IH]using(well_founded_induction N.lt_wf_0);intros s pc R M P N Run Flow.
change(evaluate(While jd_test jd_body,s)=(r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s jd_test)as[[[flag]| | ]|]eqn:G;try solve[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ apply bool_decide_spec in Z;subst flag;injection Run as <- <-;split;[reflexivity|].
cbn[jd_test eval]in G;rewrite P,N in G;change(Some(ValWord(if word_lo pc len then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc)(w2n len));[discriminate G|lia]. }
destruct(clock s=?0);[injection Run as <- <-;destruct Flow as[H|[v H]];discriminate H|].
destruct(evaluate(jd_body,dec_clock s))as[[exit|]u]eqn:E.
{ pose proof(falls_through_sound jd_body eq_refl _ _ _ E)as F0.
destruct exit;try contradiction;injection Run as <- <-;destruct Flow as[H|[returned H]];discriminate H. }
pose proof(jd_advance (dec_clock s) u M E)as Drop.
change(jd_rank u<jd_rank s)in Drop.
destruct(jd_pc_delta (dec_clock s) u pc P E)as(d & Width & Next).
pose proof(counter_effect_sound (strlit "n") jd_body 0 eq_refl (dec_clock s) len N)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
destruct(IH(jd_rank u) ltac:(lia) u (pc+d)%w eq_refl (mapped_preserved _ _ _ _ E M) Next Same Run Flow)as(Done & Bound).
split;[exact Done|];unfold word_add in Bound;rewrite w2n_n2w in Bound.
pose proof(N.mod_le (w2n pc+w2n d)(dimword 64) ltac:(discriminate));lia.
Qed.
Theorem returning_bitmap_length {F}(s t:state 64 F) len ret:mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->w2n len+63<dimword 64.
Proof.
intros M N Run;rewrite compute_jumpdests_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & u & last & _ & _ & Alloc & Body & ->).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mu.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Ne:has_word entry(strlit "n")len)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(call_then_return _ _ _ entry last _ Body)as(args & b & lc & rt & value & z & _ & _ & Clear & Scan).
pose proof(mapped_preserved _ _ _ _ Clear (Mu:mapped(set_locals lc(dec_clock entry))))as Mz.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init & end_ & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(P:has_word start(strlit "pc")(n2w 0))by(unfold start,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Len:has_word start(strlit "n")len)by(unfold start,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
change(evaluate(Seq jd_loop bitmap_finish,start)=(Some(panSem.Return ret),end_))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(jd_loop,start))as[r mid]eqn:E.
assert(Flow:r=None \/exists v,r=Some(panSem.Return v)).
{ destruct r;[injection Loop as -> _;right;eauto|auto]. }
destruct(scan_return_length start mid len (n2w 0) r Mz P Len E Flow)as(_ & Bound).
assert(K:jd_rank start<=heapEnd)by(unfold jd_rank;destruct(eval start jd_addr)as[[[w]| | ]|];lia).
change(w2n (n2w 0:word 64))with 0 in Bound;change heapEnd with 33806089704 in K;change(dimword 64)with 18446744073709551616;lia.
Qed.
Import Qz196 Qz7e.
Lemma bitmap_call_length {F}(s t:state 64 F) xs b ls sh v:mapped s ->
Qz7e.entry_call s(strlit "compute_jumpdests")xs b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists len,b=function_body guestFn_compute_jumpdests /\ has_word(set_locals ls(dec_clock s))(strlit "n")len /\ w2n len+63<dimword 64.
Proof.
intros M (vs & _ & Look & _) Run;unfold lookup_code in Look;rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
rewrite Fn in Look;destruct(_ && _)%bool eqn:Ok;[|discriminate Look].
apply andb_true_iff in Ok as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|k a ks vs' A Tail];subst;inversion Tail as[|k' n ks' rest Sh End_];subst;inversion End_;subst.
destruct(shaped_one n (eq_sym Sh))as[len ->];injection Look as <- <- <-.
assert(N:has_word(set_locals (FUPDATE_LIST FEMPTY [(strlit "code",a);(strlit "n",ValWord len)]) (dec_clock s))(strlit "n")len)by reflexivity.
exists len;split;[reflexivity|split;[exact N|eapply returning_bitmap_length;[|exact N|exact Run];exact M]].
Qed.
End Qz4ff.
