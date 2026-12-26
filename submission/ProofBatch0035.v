From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0025 ProofBatch0013 ProofBatch0026 ProofBatch0006 ProofBatch0007 ProofBatch0021 ProofBatch0002 ProofBatch0023 ProofBatch0034 ProofBatch0010 ProofBatch0033 ProofBatch0014 ProofBatch0004 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0020 ProofBatch0022 ProofBatch0005 ProofBatch0028 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.InitE Require Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.

Module Qz460.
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
Definition invocation_launch {F}(start:state 64 F) site f args:=forall s p ls rt r t,
reached Qz1d.entry_call start site s ->live_launch_chain start s ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->live_launch_chain start t.


Definition local_destination(dst:option(varkind*varname)):=match dst with Some(Global,_)=>false|_=>true end.
End Qz460.

Module Qz461.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz7e Qz51 Qz45b Qz45f Qz460.
Open Scope N_scope.
Local Opaque evaluate.
Section preservation.
Context {F:Type} (root:prog 64)(start:state 64 F).
Variable invariant:state 64 F->Prop.
Hypothesis same:forall s t,memory_globals t=memory_globals s ->invariant s ->invariant t.
Definition preserves_phrase (p:prog 64):=forall s r t,reached root start p s ->
invariant s ->evaluate(p,s)=(r,t) ->launch_flow r ->invariant t.
Lemma preserves_seq a b:preserves_phrase a ->preserves_phrase b ->preserves_phrase (Seq a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Left:reached root start a s) by(eapply reached_child;[exact At|constructor]).
destruct(evaluate(a,s)) as [[x|] u] eqn:L in E.
- injection E as <- <-;exact(A _ _ _ Left Live L Flow).
- exact(B _ _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ L)) (A _ _ _ Left Live L I) E Flow).
Qed.
Lemma preserves_if e a b:preserves_phrase a ->preserves_phrase b ->preserves_phrase (If e a b).
Proof.
intros A B s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| | ]|] eqn:V in E;try solve[injection E as <- <-;contradiction].
pose proof(branch_run e a b s w V) as Path;destruct(negb _) in E,Path;
first[exact(A _ _ _ (reached_child _ _ _ _ _ _ At Path) Live E Flow)|exact(B _ _ _ (reached_child _ _ _ _ _ _ At Path) Live E Flow)].
Qed.
Lemma preserves_decl x sh e p:preserves_phrase p ->preserves_phrase (Dec x sh e p).
Proof.
intros P s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [v|] eqn:V in E;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Shape in E;[apply bool_decide_spec in Shape|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st) in E end;destruct(evaluate(p,en)) as [o u] eqn:Run in E;injection E as <- <-.
assert(Child:reached root start p en) by(eapply reached_child;[exact At|eapply dec_run;eassumption]).
pose proof(P _ _ _ Child (same s en eq_refl Live) Run Flow) as L.
match goal with |-invariant ?z=>exact(same u z eq_refl L) end.
Qed.
Definition preserves_invocation site f args:=forall s p ls rt r t,
reached root start site s ->invariant s ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
finish_or_error r ->invariant t.
Lemma preserves_bound_call x sh f args p:
preserves_invocation (DecCall x sh f args p) f args ->preserves_phrase p ->preserves_phrase (DecCall x sh f args p).
Proof.
intros Fn Tail s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction];apply andb_true_iff in Sh as (S & T);apply bool_decide_spec in S,T.
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st) in E end;destruct(evaluate(p,en)) as [o z] eqn:P in E;injection E as <- <-.
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before.
assert(AtP:reached root start p en) by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(Tail _ _ _ AtP (same u en eq_refl Before) P Flow) as Last.
match goal with |-invariant ?res=>exact(same z res eq_refl Last) end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)) end.
Qed.
Lemma preserves_plain_call dst f args:local_destination dst=true ->
preserves_invocation (panLang.Call(Some(dst,None))f args)f args ->preserves_phrase (panLang.Call(Some(dst,None))f args).
Proof.
intros Local Fn s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before.
destruct dst as [[[|] key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;
match goal with |-invariant ?z=>exact(same u z eq_refl Before) end.
- injection E as <- <-;match goal with |-invariant ?z=>exact(same u z eq_refl (Fn _ _ _ _ _ _ At Live Enter B Flow)) end.
Qed.

End preservation.
End Qz461.

Module Qz462.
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
Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz2ff.
Definition driver_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Definition driver_sequence:=Seq frame_loop driver_return.
End Qz462.

Module Qz463.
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
Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b Qz44d.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz1c5 Qz2f3.
Import Qz451 Qz2ff.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qze9 Qz1d Qz3 Qz17 Qz5f Qz7e Qzf9 Qz230 Qz237 Qz23a Qz23e Qz23c.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz240 Qz23f Qz1c7 Qz241 Qz243 Qz233 Qz235 Qz5.
Import Qz244 Qz245 Qz278 Qz279.
Import Qz27a Qz27f.
Import Qz293 Qz292 Qz294 Qz28f Qz28a.
Import Qz295 Qz296.
Import Qz28c Qz28b Qzfd Qz27c Qz1a2.
Import Qzce Qz2a4 Qz1bb Qz264 Qz277.
Import words.
Import Qz1c6 Qz1c5 Qz2b5 Qz2bb Qzdb Qz7b Qzc Qz7d Qz7e Qzf Qz6f.
Import Qz2c0.
Import Qz2c1 Qz2cd.
Import Qz2c9 Qz2d3 Qz2e1 Qz2dc.
Import Qz2e3 Qzd2 Qzfe Qz14b Qzbc.
Import Qz462 Qz451 Qz2f2.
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
End Qz463.

Module Qz464.
Import Base Classical.
Import string.
Import finite_map.
Import words.

Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5.
Open Scope N_scope.

Import Qz51 Qz52.
Fixpoint arithmetic_read_only allow (p:prog 64):=match p with
|Primitive _ _ _|panLang.Break|panLang.Continue=>true
|Call None f _|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>allow f
|Call _ _ _=>false
|Seq p q|If _ p q=>arithmetic_read_only allow p && arithmetic_read_only allow q
|While _ p|Dec _ _ _ p=>arithmetic_read_only allow p
|DecCall _ _ f _ p=>allow f && arithmetic_read_only allow p
|_=>read_only allow p end.
Local Opaque guest_table evaluate.
Theorem arithmetic_read_only_sound {F} allow (env:@read_env F allow) p:
arithmetic_read_only allow p=true ->@preserves_data F p.
Proof.
induction p;cbn [arithmetic_read_only];try solve[apply(read_only_sound allow env)].
- intros Q st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(IHp Q (set_locals _ st) _ _ C B).
- intros _ st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _);[destruct(pan_primop _ _);[destruct(is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [o u] eqn:B;pose proof(IHp1 A _ _ _ C B) as Mem.
destruct o;[injection E as <- <-;exact Mem|exact(eq_trans(IHp2 D _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E) Mem)].
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(negb _);[exact(IHp1 A _ _ _ C E)|exact(IHp2 D _ _ _ C E)].
- intro Q;apply while_preserves_data,IHp,Q.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- intros _ st t r C E;rewrite evaluate_eqn in E;injection E as <- <-;reflexivity.
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try solve[intros H;discriminate H].
all: intros A st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity];
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity];
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(env _ A _ _ _ _ L (set_locals ls(dec_clock st)) _ _ C B) as Mem;
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem];
destruct(negb _) in E;try destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;exact Mem.
- intros Q st t r C E;apply Bool.andb_true_iff in Q as [A D];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;reflexivity].
rewrite C in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(env _ A _ _ _ _ L (set_locals ls(dec_clock st)) _ _ C B) as Mem.
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;exact Mem].
destruct(_ && _)%bool;[|injection E as <- <-;exact Mem];destruct(evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
exact(eq_trans(IHp D (set_var m v(set_locals(locals st)u)) _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Y) Mem).
Qed.
Fixpoint arithmetic_reader (fuel:nat) f:=match fuel with
|O=>false|S n=>match FLOOKUP guest_table f with Some(_, (p,_))=>arithmetic_read_only (arithmetic_reader n) p|None=>false end end.
Theorem arithmetic_reader_sound {F} fuel:@read_env F (arithmetic_reader fuel).
Proof.
induction fuel as [|n IH];intros f Q;[discriminate Q|];cbn [arithmetic_reader] in Q.
destruct(FLOOKUP guest_table f) as [[args [b rt]]|] eqn:D in Q;[|discriminate Q].
intros vs pc ls sh L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(arithmetic_read_only_sound _ IH b Q).
Qed.
End Qz464.

Module Qz465.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz7e Qz51 Qz45b Qz45f Qz460.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz461 Qz387 Qz6f.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with
|StoreByte _ _=>true
|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q
|Seq x y|If _ x y=>ordinary_with_bytes x &&ordinary_with_bytes y
|_=>ordinary_or_raise p end.
Lemma byte_flow_sound {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->ordinary_exit r.
Proof.
induction p;cbn [ordinary_with_bytes];intros H st t r E;try solve[exact(ordinary_or_raise_sound _ H _ _ _ E)].
all:try solve[eapply(ordinary_while _ _ (IHp H));exact E].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
destruct(evaluate(p,_)) as[o u] eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
- destruct(eval st e) as[[[w]| | ]|],(eval st e0) as[[[v]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(mem_store_byte _ _ _ _ _);injection E as <- _;exact Logic.I.
- apply andb_true_iff in H as[A B];destruct(evaluate(p1,st)) as[[o|]u] eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply andb_true_iff in H as[A B];destruct(eval st e) as[[[w]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact Logic.I];destruct(lookup_code _ _ _) as[[pc[ls rt]]|];[|injection E as <- _;exact Logic.I].
destruct(clock st=?0);[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_)) as[[o|]u];[destruct o|];try solve[injection E as <- _;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- _;exact Logic.I];destruct(evaluate(p,_)) as[o z] eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Theorem preserves_ordinary_while {F} root(start:state 64 F)(P:state 64 F->Prop) g p:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->ordinary_with_bytes p=true ->
preserves_phrase root start P p ->preserves_phrase root start P (While g p).
Proof.
intros Same Safe Body s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> r t At Credit E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:On;[|injection E as <- <-;exact Credit].
destruct(clock s=?0) eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0) by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start p(dec_clock s)) by(exact(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ _ G Nz Tick))).
assert(Fund:P(dec_clock s)) by exact(Same s (dec_clock s) eq_refl Credit).
destruct(evaluate(p,dec_clock s)) as[[v|]u] eqn:B.
- pose proof(byte_flow_sound p Safe _ _ _ B) as Ord;destruct v;try contradiction;
injection E as <- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ B);cbn [clock dec_clock set_clock] in *;lia).
apply(IH (clock u) L u eq_refl r t (reached_child _ _ _ _ _ _ At (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I) E Flow).
Qed.
End Qz465.

Module Qz466.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz461 Qz460 Qz51 Qz7e Qz19d Qz31f Qz5 Qz3.
Import Qz465 Qz387.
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
End Qz466.

Module Qz467.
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
Import Qz464 Qz350 Qz466 Qz461 Qz45b Qz45f Qz31f.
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
End Qz467.

Module Qz468.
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
(forall s p ls rt,reached root start site s ->Qz7e.entry_call s f args p ls rt ->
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
End Qz468.

Module Qz469.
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
Import Qz322 Qz2c9 Qz2b7 Qz7f Qzdb Qz5 Qz3.
Open Scope N_scope.
Definition snapshot_store:prog 64:=Store(gas_addr(strlit "cur_cont")24)(Var Local(strlit "snapshot")).
Example snapshot_cut_shape:snapshot_prefix=Seq Skip(DecCall(strlit "snapshot") One (strlit "state_snapshot") [] (Seq snapshot_store Skip)).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma snapshot_effect {F} (s t:state 64 F) rec:
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(snapshot_prefix,s)=(None,t) ->
globals t=globals s /\forall addr,addr<>(rec+n2w 24)%w ->memory t addr=memory s addr.
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP option.OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_locals dec_clock globals] in E.
change (globals(dec_clock s)) with (globals s) in E.
destruct(FLOOKUP(globals s)(strlit "journal_n")) as [v|] eqn:V;[|discriminate E].
destruct(_<=?_) eqn:Size;[|discriminate E].
destruct(_ && _)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as [Shape _];apply bool_decide_spec in Shape;destruct v as [atom|fields|nm fields];try discriminate Shape.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn snapshot_store) in E.
cbn [snapshot_store evaluate_body] in E.
match type of E with context[eval ?u (gas_addr _ _)]=>rewrite(gas_address_eval u _ _ 24 Cur) in E end.
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn [ValWord flatten] in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem) as [m|] eqn:Store end;[|discriminate E].
rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;injection E as <-.
split;[reflexivity|intros addr Sep];apply(misses_words_sound addr (rec+n2w 24)%w [atom] (memaddrs s) (memory s) m);[split;[exact Sep|exact I]|exact Store].
Qed.

Import Qz2a0 Qz46 Qz248 Qz2c8 Qz191 Qz2a3 Qz51.
End Qz469.

Module Qz46a.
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
Import Qz34f Qz469 Qz7f Qz196 Qz19d Qz1.
Definition snapshot_before_start:prog 64:=Seq snapshot_store process_launch_tail.
Definition root_snapshot_bind:prog 64:=DecCall(strlit "snapshot")One(strlit "state_snapshot")[]snapshot_before_start.
Example root_prepare_tail_shape:prepared=Seq panLang.Skip root_snapshot_bind.
Proof. reflexivity. Qed.
Definition is_snapshot_address(e:exp 64):=match e with Op Add [Var Global k;Const w]=>bool_decide(k=strlit "cur_cont") &&bool_decide(w=n2w 24)|_=>false end.
Definition is_snapshot_var(e:exp 64):=match e with Var Local k=>bool_decide(k=strlit "snapshot")|_=>false end.
Definition is_snapshot_store(p:prog 64):=match p with panLang.Store a e=>is_snapshot_address a &&is_snapshot_var e|_=>false end.
Definition before_start_mark(p:prog 64):=match p with Seq a b=>is_snapshot_store a &&at_start_tail b|_=>false end.
Definition snapshot_bind_mark(p:prog 64):=match p with DecCall k One f [] b=>
bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&before_start_mark b|_=>false end.
Definition prepared_mark(p:prog 64):=match p with Seq panLang.Skip b=>snapshot_bind_mark b|_=>false end.
Example snapshot_origins:origins_checked at_start_tail before_start_mark no_origin /\
origins_checked before_start_mark snapshot_bind_mark no_origin /\origins_checked snapshot_bind_mark prepared_mark no_origin.
Proof. vm_compute;repeat split;reflexivity. Qed.
Ltac solve_mark_match H:=repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
Lemma snapshot_store_exact p:is_snapshot_store p=true ->p=snapshot_store.
Proof.
destruct p;try discriminate;cbn [is_snapshot_store];rewrite andb_true_iff;intros(A & B).
unfold is_snapshot_address in A;solve_mark_match A;apply andb_true_iff in A as(K & W);apply bool_decide_spec in K,W;subst.
unfold is_snapshot_var in B;solve_mark_match B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma before_start_exact p:before_start_mark p=true ->p=snapshot_before_start.
Proof. destruct p;try discriminate;cbn [before_start_mark];rewrite andb_true_iff;intros(A & B);rewrite(snapshot_store_exact _ A),(start_tail_exact _ B);reflexivity. Qed.
Lemma snapshot_bind_exact p:snapshot_bind_mark p=true ->p=root_snapshot_bind.
Proof.
intro H;unfold snapshot_bind_mark in H;solve_mark_match H;repeat rewrite andb_true_iff in H;destruct H as((K & N) & B).
apply bool_decide_spec in K,N;subst;rewrite(before_start_exact _ B);reflexivity.
Qed.
Lemma prepared_exact p:prepared_mark p=true ->p=prepared.
Proof. intro H;unfold prepared_mark in H;solve_mark_match H;rewrite(snapshot_bind_exact _ H);reflexivity. Qed.
Local Opaque guest_table guestAst evaluate.
End Qz46a.

Module Qz46b.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f.

Import Qz320.
Section catalogue.
Variable selected:prog 64->bool.
Fixpoint collect_sites(p:prog 64):list(prog 64):=
(if selected p then [p] else []) ++match p with
|Seq a b|If _ a b=>collect_sites a++collect_sites b
|While _ a|Dec _ _ _ a|DecCall _ _ _ _ a|Call(Some(_,Some(_,(_,a))))_ _=>collect_sites a
|_=>[] end.
Definition collect_decl(d:funname*(list(varname*shape)*(prog 64*shape))):=collect_sites(fst(snd(snd d))).
Definition guest_sites root:=collect_sites root++List.flat_map collect_decl (functions guestAst).
Lemma callable_sites fs f args p rt:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map collect_decl fs).
Proof.
intros D q I;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as[v|] eqn:V;[|discriminate D];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;apply in_flat_map;exists(f,(args,(p,rt)));split;assumption.
Qed.
Lemma guest_called_sites f args p rt:FLOOKUP guest_table f=Some(args,(p,rt)) ->
forall q,List.In q(collect_sites p) ->List.In q(List.flat_map collect_decl (functions guestAst)).
Proof. exact(callable_sites (functions guestAst) f args p rt). Qed.
Local Opaque guestAst guest_table.
Lemma called_sites {F} root(s:state 64 F) f xs p ls rt:
code s=guest_table ->entry_call s f xs p ls rt ->
forall q,List.In q(collect_sites p) ->List.In q(guest_sites root).
Proof.
intros C (vs & _ & L & _) q I;unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as[[params [b sh]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];apply in_or_app;right;exact(guest_called_sites _ _ _ _ D q I).
Qed.
Lemma reached_sites {F} root(start s:state 64 F) p:code start=guest_table ->reached root start p s ->
forall q,List.In q(collect_sites p) ->List.In q(guest_sites root).
Proof.
intros Code R;induction R as[|a u b v At IH Edge].
- intros;apply in_or_app;auto.
- pose proof(path_code _ _ Code _ _ At) as Cu;destruct Edge;intros q0 I.
all:try solve[eapply called_sites;[exact Cu|eassumption|exact I]].
all:try solve[exact(IH q0 I)].
all:apply IH;cbn [collect_sites];apply in_or_app;right;try assumption.
all:try solve[apply in_or_app;auto].
destruct(negb _) in I;apply in_or_app;auto.
Qed.
Theorem reached_selected {F} root(start s:state 64 F) p:code start=guest_table ->reached root start p s ->
selected p=true ->List.In p(guest_sites root).
Proof.
intros C R S;apply(reached_sites root start s p C R);destruct p;cbn [collect_sites];apply in_or_app;left;rewrite S;left;reflexivity.
Qed.
End catalogue.
End Qz46b.

Module Qz46c.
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
Definition after_open_site:=Seq preparation prepared.
Definition root_open_cont:=Seq panLang.Skip after_open_site.
Definition preparation_parent(p:prog 64):=match p with Seq _ b=>prepared_mark b|_=>false end.
Definition open_cont_mark(p:prog 64):=match p with Seq panLang.Skip b=>preparation_parent b|_=>false end.
Definition sole_parent(mark:prog 64->bool)(parent:prog 64):=
origins_checked mark(immediate_mark mark)no_origin /\
guest_sites(immediate_mark mark) Qz1d.entry_call=[parent] /\
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)Qz1d.entry_call=true /\ mark Qz1d.entry_call=false.
Example preparation_origins:sole_parent prepared_mark after_open_site /\sole_parent preparation_parent root_open_cont /\sole_parent open_cont_mark root_open.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma recover_sole_parent {F} mark parent(start s:state 64 F) q:
sole_parent mark parent ->code start=guest_table ->reached Qz1d.entry_call start q s ->mark q=true ->
exists x,reached Qz1d.entry_call start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & Initial & Off) C At M.
destruct(reached_incoming mark _ _ D P Qz1d.entry_call start s q C Initial Off At M)
as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C R Matched) as I;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Theorem reached_preparation_operand_origin {F}(start s:state 64 F):code start=guest_table ->
reached Qz1d.entry_call start prepared s ->exists x u en z ret,
reached Qz1d.entry_call start root_open x /\
reached Qz1d.entry_call start (function_body guestFn_frame_open) en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
has_word en(strlit "kind")(n2w 0) /\ (exists msg,has_word en(strlit "msg")msg /\has_word x(strlit "msg")msg) /\memory_globals en=memory_globals x /\ memory_globals u=memory_globals z /\
reached Qz1d.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl) as(u & Ready & Step);unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End Qz46c.

Module Qz46d.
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
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz1a6.
Theorem charge_placed_chain {F} (s t:state 64 F) ev rec tail amount ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n amount=chain_weight s ((ev,rec)::tail).
Proof.
intros M (Ev & Cur & Ch) Place Amt Run;destruct(placed_basic _ _ _ Place) as (Room & Sep).
destruct(charge_gas_frame s t ev ret Ev Run) as (G & Writes).
assert(Outside:forall a,outside_live_frame ev a ->memory t a=memory s a).
{ intros a H;apply Writes;apply(separated_live_slot ev a _ H Room);lia. }
assert(Eff:inside_frame_effect s t ev) by(split;[rewrite G;reflexivity|split;[rewrite G;reflexivity|exact Outside]]).
destruct(active_chain_effect s t ev rec tail Ch Sep Eff) as (Next & Same).
destruct(gas_cell s ev 64) as [before] eqn:R.
assert(Dom:memaddrs s(ev+n2w 64)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
destruct(charge_gas_debit s t ev before amount ret Ev Amt (frame_slot_read _ ev 64 before Ev Dom R) Run) as (after & New & Debit).
split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|exact Next]]|].
change(frame_weight t (ev,rec)+chain_weight t tail+w2n amount=frame_weight s (ev,rec)+chain_weight s tail).
rewrite Same;unfold frame_weight,runnable_bit,cell_nat;cbn [fst snd];unfold gas_cell in *.
rewrite(Outside _ (proj1 Sep 32 ltac:(cbv [record_offsets List.In];tauto))),New,R.
assert(Keep:forall i,i<280 ->i<>64 ->i<>184 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i Bound N64 N184;apply Writes;intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite(Keep 104 ltac:(lia) ltac:(lia) ltac:(lia)),(Keep 192 ltac:(lia) ltac:(lia) ltac:(lia));lia.
Qed.
Import Qz51 Qz52.
Lemma store_no_exception {F} a e (s t:state 64 F) tag err:
evaluate(Store a e,s)<>(Some(Exception tag err),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];repeat match goal with
|-context[match ?x with _=>_ end]=>destruct x
| |-context[if ?b then _ else _]=>destruct b end;discriminate.
Qed.
Lemma charge_exception_unchanged {F} (s t:state 64 F) tag err:
code s=guest_table -> evaluate(function_body guestFn_charge_gas,s)=(Some(Exception tag err),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;rewrite evaluate_eqn in E;cbn [function_body guestFn_charge_gas body evaluate_body] in E.
destruct(eval s _) as [v|] eqn:V in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(?p,?st)]=>set(entry:=st) in E;destruct(evaluate(p,entry)) as [o u] eqn:Run in E end;injection E as -> <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?guard,entry)]=>destruct(evaluate(guard,entry)) as [[res|] v1] eqn:Guard in Run;
[injection Run as -> <-;exact(read_only_sound _ no_reads_sound guard eq_refl entry v1 _ C Guard)|] end.
exfalso;do 2 (rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;
lazymatch type of Run with context[evaluate(Store ?a ?e,?st)]=>let v2:=fresh "next" in destruct(evaluate(Store a e,st)) as [[res|] v2] eqn:Put in Run;
[injection Run as -> <-;exact(store_no_exception a e st _ _ _ Put)|clear Put] end).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
Qed.
End Qz46d.

Module Qz46e.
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
Import Qz46d Qz4c Qz4d Qz51 Qze5 Qzd8 Qz2b2.
Lemma mapped_scalar_store {F} a e (s:state 64 F) p w:
eval s a=Some(ValWord p) ->eval s e=Some(ValWord w) ->memaddrs s p ->exists t,evaluate(Store a e,s)=(None,t).
Proof.
intros Addr V D;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Addr,V;cbn [ValWord flatten mem_stores];unfold mem_store.
destruct(classical_dec _) as [In|Out];[eexists;reflexivity|contradiction].
Qed.
Theorem placed_charge_outcome {F} (s t:state 64 F) ev amount r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->(exists v,r=Some(panSem.Return v)) \/ (exists tag err,r=Some(Exception tag err)) \/ memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Amt E;assert(D:forall i,List.In i [64;184] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access _ _ _ M Frame);destruct I as [<-|[<-|[]]];vm_compute;congruence. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (D _ (or_introl eq_refl)) R) as Read.
rewrite evaluate_eqn in E;cbn [function_body guestFn_charge_gas body evaluate_body] in E;change(eval s (gas_load(strlit "ev")64)=Some(ValWord reg)) in Read;unfold gas_load,gas_addr in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord reg))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in E;rewrite(evaluate_eqn(Seq x y)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
assert(Bal:has_word entry(strlit "gl") reg) by reflexivity.
assert(Cost:has_word entry(strlit "amount") amount) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Amt).
rewrite Bal,Cost in E;cbn [ValWord] in E.
destruct(word_cmp Lower reg amount).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
rewrite(evaluate_eqn(Raise _ _)) in E;cbn [evaluate_body eval] in E.
destruct(FLOOKUP _ _) in E;[destruct(_ && _)%bool in E|];injection E as <- <-;eauto.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E.
rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Diff:eval entry(Op Sub [Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(reg-amount)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
destruct(mapped_scalar_store _ _ entry _ _ (gas_address_eval entry _ ev 64 Ev) Diff (D _ (or_introl eq_refl))) as (u & Put).
unfold gas_addr in Put;rewrite Put in E;cbn iota in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(store_keeps_bindings _ _ _ _ Put) as (Loc & Glob).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Glob;exact Ev).
assert(Au:has_word u(strlit "amount")amount) by(unfold has_word;rewrite Loc;exact Cost).
assert(Du:memaddrs u(ev+n2w 184)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ Put));apply D;cbn;auto).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval entry _ ev 64 Ev) Diff Put) as (_ & _ & Other).
assert(Pu:gas_cell u ev 184=panSem.Word spent) by(unfold gas_cell;rewrite Other by frame_offsets;exact P).
pose proof(sum_of_loads u _ _ _ _ (frame_slot_read u ev 184 spent Eu Du Pu) (Au:eval u(Var Local(strlit "amount"))=Some(ValWord amount))) as Sum.
destruct(mapped_scalar_store _ _ u _ _ (gas_address_eval u _ ev 184 Eu) Sum Du) as (v & Add).
unfold Qzda.frame_slot,gas_load,gas_addr in Add;rewrite Add in E;cbn iota in E;rewrite(evaluate_eqn(panLang.Return _)) in E;cbn [evaluate_body eval] in E;lazymatch type of E with context[if ?b then _ else _]=>assert(B:b=true) by reflexivity;rewrite B in E end;injection E as <- _;eauto.
Qed.
Import Qz2f1.
Theorem every_placed_charge {F} (s t:state 64 F) ev rec tail amount r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(r,t) ->
current_chain t ev rec tail /\
chain_weight t ((ev,rec)::tail)+(match r with Some(panSem.Return _)=>w2n amount|_=>0 end)=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Amt Run.
destruct(placed_charge_outcome s t ev amount r M (proj1 Place) (proj1 Ch) Amt Run) as [(v & ->)|[(tag & err & ->)|Same]].
- exact(charge_placed_chain s t ev rec tail amount v M Ch Place Amt Run).
- pose proof(charge_exception_unchanged _ _ _ _ (proj1 M) Run) as Same.
destruct(same_memory_chain _ _ _ _ _ Same Ch) as (Ct & Eq);split;[exact Ct|lia].
- destruct r as [res|];[destruct res|];try solve[destruct(same_memory_chain _ _ _ _ _ Same Ch) as (Ct & Eq);split;[exact Ct|lia]].
exact(charge_placed_chain s t ev rec tail amount _ M Ch Place Amt Run).
Qed.
End Qz46e.

Module Qz46f.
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
Definition stable_phrase(p:prog 64):=keeps_key(strlit "cur_cont")leaves_active p &&checked_writes p.
Definition stable_site {F}(start:state 64 F)(p:prog 64):=forall s,reached Qz1d.entry_call start p s ->live_launch_chain start s ->
throws_directly p=false ->ordinary_launch_footprint start s p.


Definition stable_call_site {F}(start:state 64 F) site f args:=forall s p ls rt,reached Qz1d.entry_call start site s ->
live_launch_chain start s ->Qz7e.entry_call s f args p ls rt ->throws_directly p=false ->ordinary_launch_footprint start(set_locals ls(dec_clock s))p.
End Qz46f.

Module Qz470.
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
Inductive launch_plan:=Unsupported | Both (left right:launch_plan) | ProtectPhrase (p:prog 64)
| ProtectCallee (site:prog 64)(f:mlstring)(args:list(exp 64)) | EnterCallee (site:prog 64)(f:mlstring)(args:list(exp 64)).
Definition plan_invocation site f args:=if leaves_active f then ProtectCallee site f args else EnterCallee site f args.
Fixpoint analyze_launch(p:prog 64):launch_plan:=
if stable_phrase p then ProtectPhrase p else match p with
| Seq a b|If _ a b=>Both(analyze_launch a)(analyze_launch b)
| Dec _ _ _ b=>analyze_launch b
| DecCall _ _ f args b=>Both(plan_invocation p f args)(analyze_launch b)
| panLang.Call(Some(dst,None))f args=>if local_destination dst then plan_invocation p f args else Unsupported
| _=>Unsupported end.
Fixpoint launch_requirements {F}(start:state 64 F)(plan:launch_plan):Prop:=match plan with
| Unsupported=>False|Both l r=>launch_requirements start l /\launch_requirements start r
| ProtectPhrase p=>stable_site start p|ProtectCallee site f args=>stable_call_site start site f args
| EnterCallee site f args=>calls_here site f args ->invocation_launch start site f args end.




Fixpoint permitted_launch (allows:mlstring->bool)(plan:launch_plan):bool:=match plan with
| Unsupported=>false|Both l r=>permitted_launch allows l &&permitted_launch allows r
| ProtectPhrase _|ProtectCallee _ _ _=>true|EnterCallee _ f _=>allows f end.
End Qz470.

Module Qz471.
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
Fixpoint spatial_launch_sites {F}(start:state 64 F)(p:launch_plan):Prop:=match p with
|Both l r=>spatial_launch_sites start l /\spatial_launch_sites start r
|ProtectPhrase q=>stable_site start q|ProtectCallee site f args=>stable_call_site start site f args
| _=>True end.
End Qz471.

Module Qz472.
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
Definition activation_name op:=match op:N with
|240=>strlit "op_create"|241=>strlit "op_call"|242=>strlit "op_callcode"
|244=>strlit "op_delegatecall"|245=>strlit "op_create2"|_=>strlit "op_staticcall" end.
Definition handler_leaf (f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
End Qz472.

Module Qz473.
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
Definition generic_decls:=[guestFn_generic_call;guestFn_generic_create].
Definition handler_decls:=[guestFn_op_create;guestFn_op_call;guestFn_op_callcode;guestFn_op_delegatecall;guestFn_op_create2;guestFn_op_staticcall].


Definition fn_params(d:decl 64):=match d with Function fd=>params fd|_=>[] end.


Definition opcode_decl(op:N):decl 64:=match op with
|240=>guestFn_op_create|241=>guestFn_op_call|242=>guestFn_op_callcode|244=>guestFn_op_delegatecall|245=>guestFn_op_create2|_=>guestFn_op_staticcall end.
Lemma opcode_installed op:activation_opcode op=true ->List.In(opcode_decl op)handler_decls /\
FLOOKUP guest_table(activation_name op)=Some([],(function_body(opcode_decl op),One)).
Proof.
unfold activation_opcode;rewrite existsb_exists;intros(x & In & Eq);apply N.eqb_eq in Eq;subst op.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
all:split;[unfold opcode_decl,handler_decls;cbn [List.In];tauto|vm_compute;reflexivity].
Qed.
Local Opaque guest_table guestAst opcode_decl generic_decls handler_decls.
End Qz473.

Module Qz474.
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

Import Qz46d Qz2f6.
Definition evm_quiet {F}(p:prog 64):=forall(s t:state 64 F) v,code s=guest_table ->evaluate(p,s)<>(Some(Exception(strlit "EvmErr")v),t).
Definition quiet_environment {F}(allow:mlstring->bool):=forall f vs p ls rt,allow f=true ->
lookup_code (a:=64) guest_table f vs=Some(p,(ls,rt)) ->@evm_quiet F p.
Fixpoint check_quiet (allow:mlstring->bool)(p:prog 64):bool:=match p with
| Seq a b|If _ a b=>check_quiet allow a &&check_quiet allow b|Dec _ _ _ k=>check_quiet allow k
| DecCall _ _ f _ k=>allow f &&check_quiet allow k
| panLang.Call(Some(_,Some(tag,(_,h)))) _ _=>bool_decide(tag=strlit "EvmErr") &&check_quiet allow h
| panLang.Call(Some(_,None)) f _=>allow f
| panLang.Store _ _|Assign _ _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Local Opaque evaluate guest_table.
Theorem check_quiet_sound {F} allow (env: @quiet_environment F allow) p:check_quiet allow p=true ->@evm_quiet F p.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn [check_quiet];intro Q;try discriminate Q;intros st t val Cs E.
all:try solve[lazymatch type of E with evaluate(?q,_)=_=>exact(Qz2f6.no_throw_checked q eq_refl st t _ val E) end|exact(store_no_exception _ _ st t _ val E)].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e) as [v|];[|discriminate E];destruct(bool_decide _);[|discriminate E];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p Q en _ _ Cs B) end.
- apply andb_true_iff in Q as(A & B);destruct(evaluate(p1,st)) as [[x|] u] eqn:R;[injection E as -> _;exact(IH p1 A _ _ _ Cs R)|exact(IH p2 B _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) E)].
- apply andb_true_iff in Q as(A & B);destruct(eval st e) as [[[w]| | ]|];try discriminate E;destruct(negb _);[exact(IH p1 A _ _ _ Cs E)|exact(IH p2 B _ _ _ Cs E)].
- destruct o as [[dst h]|];[|discriminate Q];destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E].
rewrite Cs in E;destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[x|] u] eqn:R;[destruct x as [| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct dst as [[vk k]|];[destruct(is_valid_value _ _ _ _) in E|];discriminate E.
+ destruct h as [[label [key handler]]|].
* apply andb_true_iff in Q as(Tag & H);apply bool_decide_spec in Tag;subst label.
destruct(bool_decide _) eqn:Match in E;[|injection E as Eq _ _;subst tag;discriminate Match].
destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
match type of E with evaluate(_,?en)=_=>exact(IH handler H en _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) E) end.
* injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ Q L en _ _ Cs R) end.
- apply andb_true_iff in Q as(A & K);destruct(extra.OPT_MMAP _ _) as [vs|];[|discriminate E];rewrite Cs in E.
destruct(lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|discriminate E];destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[x|] u] eqn:R;[destruct x as [| | | |ret|tag exn|evt]|];try discriminate E.
+ destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(p,_)) as [r z] eqn:B;injection E as -> _;match type of B with evaluate(_,?en)=_=>exact(IH p K en _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) Cs) B) end.
+ injection E as -> -> _;match type of R with evaluate(_,?en)=_=>exact(env _ _ _ _ _ A L en _ _ Cs R) end.
Qed.
End Qz474.

Module Qz475.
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

Import Qz46d Qz2f6.
Import Qz474.
Definition current_key:=strlit "cur_cont".
End Qz475.

Module Qz476.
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

Import Qzdb.
Lemma merge_call_cut {F} tail (s t:state 64 F) child ret :
code s=guest_table -> has_word s (strlit "child") child ->
evaluate(Seq child_merge_call tail,s)=(Some(panSem.Return ret),t) ->
exists (start last u:state 64 F) value,
evaluate(function_body guestFn_incorporate_child_on_error,start)=(Some(panSem.Return value),last) /\
globals start=globals s /\ memory start=memory s /\ has_word start (strlit "child") child /\
globals u=globals last /\ memory u=memory last /\ locals u=locals s /\
evaluate(tail,u)=(Some(panSem.Return ret),t) /\evaluate(child_merge_call,s)=(None,u).
Proof.
intros Code Child E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn child_merge_call) in E.
cbn [child_merge_call evaluate_body extra.OPT_MMAP eval] in E;rewrite Child in E.
assert (Fn:FLOOKUP guest_table (strlit "incorporate_child_on_error")=
Some ([(strlit "child",One)],(function_body guestFn_incorporate_child_on_error,One))) by (vm_compute;reflexivity).
cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite Code,Fn in E.
destruct (_ && _)%bool eqn:Shape in E;[|discriminate E].
destruct (clock s=?0) eqn:Tick in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate (function_body guestFn_incorporate_child_on_error,_)) as [[r|] last] eqn:Body;try discriminate E.
destruct r;try discriminate E;destruct (negb _) eqn:Valid in E;[discriminate E|].
lazymatch type of Body with evaluate(_,?st)=_=>exists st,last,(set_locals (locals s) last),v end.
split;[exact Body|];repeat split;try exact E;try reflexivity.
rewrite evaluate_eqn;cbn [child_merge_call evaluate_body extra.OPT_MMAP eval];rewrite Child;cbn [option.OPTION_BIND Basics.compose];unfold lookup_code;rewrite Code,Fn,Shape,Tick,fix_clock_evaluate,Body,Valid;reflexivity.
Qed.
End Qz476.

Module Qz477.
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


Import Qz7e Qzda.
Lemma repay_stores_cut {F} tail (s t:state 64 F) ev reg reservoir spill rep ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
has_word s repay_key rep -> eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\
memory u (ev+n2w 64)%w=panSem.Word(reg+rep)%w /\
memory u (ev+n2w 72)%w=panSem.Word(reservoir-rep)%w /\
memory u (ev+n2w 192)%w=panSem.Word(spill-rep)%w /\reached(repay_stores tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev Rep R B S Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Credit & Tail).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Debit & Tail').
destruct (return_after_store _ _ _ _ _ _ Tail') as (z & Clear & End).
assert (K:eval s repay_value=Some(ValWord rep)) by exact Rep.
pose proof (sum_of_loads s _ _ _ _ R K) as A.
pose proof (gas_address_eval s _ ev 64 Ev) as P.
destruct (stored_word _ _ _ _ _ _ P A Credit) as (_ & C & First).
destruct (store_keeps_bindings _ _ _ _ Credit) as (Lu & Gu).
assert (Eu:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite Gu;exact Ev).
assert (Ku:eval u repay_value=Some(ValWord rep)) by (change (FLOOKUP (locals u) repay_key=Some(ValWord rep));rewrite Lu;exact Rep).
assert (Bu:eval u (frame_slot 72)=Some(ValWord reservoir)) by
(eapply other_slot_load;[exact Ev|exact P|exact B|exact Credit|frame_offsets|eauto]).
assert (Su:eval u (frame_slot 192)=Some(ValWord spill)) by
(eapply other_slot_load;[exact Ev|exact P|exact S|exact Credit|frame_offsets|eauto]).
assert (D:eval u (Op Sub [frame_slot 72;repay_value])=Some(ValWord(reservoir-rep)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bu,Ku;reflexivity).
pose proof (gas_address_eval u _ ev 72 Eu) as Q.
destruct (stored_word _ _ _ _ _ _ Q D Debit) as (_ & B' & Other).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Lv & Gv).
assert (Ev':FLOOKUP (globals v) (strlit "ev")=Some(ValWord ev)) by (rewrite Gv;exact Eu).
assert (Kv:eval v repay_value=Some(ValWord rep)) by (change (FLOOKUP (locals v) repay_key=Some(ValWord rep));rewrite Lv;exact Ku).
assert (Sv:eval v (frame_slot 192)=Some(ValWord spill)) by
(eapply other_slot_load;[exact Eu|exact Q|exact Su|exact Debit|frame_offsets|eauto]).
assert (D':eval v (Op Sub [frame_slot 192;repay_value])=Some(ValWord(spill-rep)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Sv,Kv;reflexivity).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval v _ ev 192 Ev') D' Clear) as (_ & S' & Other').
exists z;split;[exact End|];split;[rewrite Other',Other by frame_offsets;exact C|].
split;[rewrite Other' by frame_offsets;exact B'|split;[exact S'|]].
split;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Credit)]|exact(seq_right_run _ _ _ _ Debit)]|exact(seq_right_run _ _ _ _ Clear)]|].
intros a Out;rewrite Other',Other,First;[reflexivity|apply Out;cbn;auto|apply Out;cbn;auto|apply Out;cbn;auto].
Qed.
End Qz477.

Module Qz478.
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


Import Qzda Qz2d4.
Import Qz477 Qz7e Qz1a3.
Theorem repayment_execution_cut {F} tail (s t:state 64 F) ev reg reservoir spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_region tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\ code u=code t /\
memory u (ev+n2w 64)%w=panSem.Word regular' /\
memory u (ev+n2w 72)%w=panSem.Word reservoir' /\
memory u (ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min (w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir /\
w2n regular'+w2n spill'<=w2n reg+w2n spill /\reached(repay_region tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (x & last & Init & Body & ->).
change (eval s (frame_slot 72)=Some x) in Init;rewrite B in Init;injection Init as <-.
set (entry:=set_var repay_key (ValWord reservoir) s) in *.
assert (Rep:has_word entry repay_key reservoir) by
(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Cond:eval entry (Cmp Lower (frame_slot 192) repay_value)=
Some(ValWord(if w2n spill <? w2n reservoir then n2w 1 else n2w 0))).
{ assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S.
cbn [eval];rewrite Sp;change (eval entry repay_value) with (FLOOKUP (locals entry) repay_key);rewrite Rep.
cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If (Cmp Lower (frame_slot 192) repay_value) (Assign Local repay_key (frame_slot 192)) panLang.Skip).
assert(At:reached(repay_region tail)s (Seq test (repay_stores tail)) entry) by(eapply reached_child;[apply reached_root|apply dec_run with (val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite Cond in Body.
match goal with |- ?conclusion=>assert (Post:forall (st:state 64 F) v,
FLOOKUP (globals st) (strlit "ev")=Some(ValWord ev) ->
has_word st repay_key v -> w2n v=N.min (w2n reservoir) (w2n spill) ->
eval st (frame_slot 64)=Some(ValWord reg) -> eval st (frame_slot 72)=Some(ValWord reservoir) ->
eval st (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,st)=(Some(panSem.Return ret),last) -> evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion) end.
{ intros st v G K Min R' B' S' E Test Same.
destruct (repay_stores_cut _ _ _ _ _ _ _ _ _ G K R' B' S' E) as (u & Tail & C & D & Z & Cut & Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(repay_region tail)s tail u) by(eapply reached_trans;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a) by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(word_add_no_gain reg v).
all:try rewrite !word_sub_w2n by (apply WORD_LS;lia);lia. }
destruct (w2n spill <? w2n reservoir) eqn:L in Body.
- apply N.ltb_lt in L;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite (evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S;rewrite Sp in Body.
destruct (is_valid_value _ _ _ _) eqn:Valid in Body;[|discriminate Body].
eapply (Post (set_var repay_key (ValWord spill) entry) spill);try eassumption;try lia.
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _) L).
change(evaluate(Assign Local repay_key (frame_slot 192),entry)=(None,set_var repay_key (ValWord spill) entry));rewrite evaluate_eqn;cbn [evaluate_body];rewrite Sp,Valid;reflexivity.
+ reflexivity.
- apply N.ltb_ge in L;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;eapply (Post entry reservoir);try eassumption;try lia.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond;rewrite (proj2(N.ltb_ge _ _) L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ reflexivity.
Qed.
End Qz478.

Module Qz479.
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

Import Qzdb.

Import Qz152 Qz2cd Qz2d4 Qz4c.
Import Qz476 Qz478 Qz7e Qz1a3.
Definition outside_refund (parent a:word 64):=forall i,List.In i [64;72;184;192] ->a<>(parent+n2w i)%w.
Theorem success_merge_cut {F} (s t:state 64 F) parent child ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->separate_child parent child ->
(forall i,List.In i merge_offsets ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i [64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(after_repayment,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
spendable u parent<=spendable s parent+spendable s child /\
reached(function_body guestFn_incorporate_child_on_success)s after_repayment u /\
(forall a,outside_refund parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Code) as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run) as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent)) by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge) as(Gl & Merged & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent)) by(rewrite Gmid,Gl;exact G).
assert(KidMid:has_word mid(strlit "child")child) by(unfold has_word;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto)) as(pr & cr & P & Ch & Reg);destruct(Merged 72 ltac:(cbn;auto)) as(pb & cb & _ & _ & Bank).
destruct(return_after_store _ _ _ _ _ _ Tail) as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent KidMid Add) as(ps & cs & PS & CS & Debt & Other).
destruct(store_keeps_bindings _ _ _ _ Add) as(_ & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent)) by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s) by(rewrite <-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(repayment_execution_cut after_repayment w t parent (pr+cr)%w (pb+cb)%w (ps+cs)%w ret Ew)
as(u & last & rr & rb & rs & R & Mem & Cu & Rr & _ & Rs & _ & _ & Credit & Reach & Prefix).
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold gas_cell in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[congruence|]]].
split;[|split].
+ unfold spendable,cell_nat,gas_cell;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(word_add_no_gain pr cr);pose proof(word_add_no_gain ps cs);lia.
+ rewrite success_merge_site;eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+ intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
* apply Dist;cbn;auto.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End Qz479.

Module Qz47a.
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
Import Qz50.
Lemma decl_result_reached_frame {F} root (start:state 64 F) key sh e q (s t:state 64 F) r:
r<>Error ->reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some r,t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some r,u) /\state_frame t=state_frame u.
Proof.
intros OK At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[x|]eqn:X in E;[|congruence].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|congruence].
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Lemma seq_assignment_result {F} where_ key e q (s t:state 64 F) r:
r<>Error -> evaluate(Seq(Assign where_ key e)q,s)=(Some r,t) ->
exists u,evaluate(Assign where_ key e,s)=(None,u) /\ evaluate(q,u)=(Some r,t).
Proof.
intros OK E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign where_ key e,s))as[[v|]u]eqn:A in E;[|eauto].
injection E as -> <-;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;
destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];congruence.
Qed.
Definition switch_parent {F}(s:state 64 F)(parent previous:word 64):=set_global(strlit "cur_cont")(ValWord previous)(set_global(strlit "ev")(ValWord parent)s).
Theorem message_parent_switch {F} (s t:state 64 F) child rec parent previous kind msg result :
result<>Error ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord child) ->
frame_link s rec parent previous kind msg -> kind<>n2w 2 ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
exists (u last:state 64 F),reached finish_body s finish_dispatch u /\FLOOKUP (globals u) (strlit "ev")=Some(ValWord parent) /\
FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous) /\
has_word u (strlit "child") child /\ has_word u (strlit "kind") kind /\
has_word u (strlit "msg") msg /\ state_frame u=state_frame(switch_parent s parent previous) /\
evaluate(finish_dispatch,u)=(Some result,last) /\ state_frame last=state_frame t /\
code u=code s /\ memaddrs u=memaddrs s /\
(forall flag,gas_cell s rec 64=panSem.Word flag -> has_word u (strlit "new_account_charged") flag).
Proof.
intros OK Rec Child (Parent & Prev & Kind & Msg) NotCreate E.
pose proof(reached_root finish_body s) as Path.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path E) as (r & z & R & Step & Body & M0);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "cur_cont")=Some r) in R;rewrite Rec in R;injection R as <-.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body) as (c & z' & C & Step & Body' & M1);clear Path;rename Step into Path;change (FLOOKUP (globals s) (strlit "ev")=Some c) in C;rewrite Child in C;injection C as <-.
assert (P0:gas_cell s rec 0=panSem.Word parent) by (unfold gas_cell;rewrite (proj1 WORD_ADD_0);exact Parent).
Ltac restore_binding rec E i cell site ok :=
let val:=fresh "value" in let z:=fresh "result_state" in let V:=fresh "read" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ ok site E) as (val & z & V & Step & T & Mem);clear site;rename Step into site;
lazymatch type of V with eval ?st _=Some _=>
let H:=fresh "record" in assert (H:has_word st (strlit "rec") rec) by
(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof (record_value st rec i _ val H cell V) as Eq;subst val;clear H V
end;clear E;rename T into E.
restore_binding rec Body' 0 P0 Path OK. restore_binding rec Body' 16 Kind Path OK. restore_binding rec Body' 40 Msg Path OK.
destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (refund & rz & ReadRefund & Step & RefundBody & RM);clear Path;rename Step into Path.
assert (Refund:forall flag,gas_cell s rec 64=panSem.Word flag -> refund=ValWord flag).
{ intros flag W;lazymatch type of ReadRefund with eval ?st _=Some _=>
apply (record_value st rec 64 flag refund);[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact W|exact ReadRefund] end. }
clear Body';rename RefundBody into Body'.
do 5 (let val:=fresh "field" in let z:=fresh "last" in let T:=fresh "tail" in
let Mem:=fresh "mem" in destruct (decl_result_reached_frame _ _ _ _ _ _ _ _ _ OK Path Body') as (val & z & _ & Step & T & Mem);clear Path;rename Step into Path;clear Body';rename T into Body').
lazymatch type of Body' with evaluate(_,?st)=_=>set (entry:=st) in Body' end.
assert (Words:has_word entry (strlit "rec") rec /\ has_word entry (strlit "child") child /\
has_word entry (strlit "kind") kind /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "parent") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity).
destruct Words as (Re & Ch & K & M & P).
assert (Skip:eval entry (Cmp Equal (Var Local(strlit "kind")) (Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite K;cbn [ValWord word_cmp];unfold bool_decide;destruct (decide _);congruence || reflexivity. }
assert(Pre:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ unfold creation_finish_prefix;cbn[drop_declarations function_body guestFn_finish_child body];rewrite evaluate_eqn;cbn[evaluate_body];rewrite Skip;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of Body' with evaluate(Seq ?q ?rest,_) = _ =>
change q with creation_finish_prefix in Body';
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run creation_finish_prefix rest entry entry Pre))as Visit end.
rewrite evaluate_eqn in Body';cbn[evaluate_body]in Body';rewrite fix_clock_evaluate,Pre in Body';rename Body' into After.
lazymatch type of After with evaluate(Seq ?q ?rest,_)=_=>destruct(seq_assignment_result _ _ _ rest entry _ _ OK After) as (u & SetEv & Next);pose proof(reached_child _ _ _ _ _ _ Visit (seq_right_run _ _ _ _ SetEv)) as V1 end.
rewrite evaluate_eqn in SetEv;cbn [evaluate_body eval] in SetEv;rewrite P in SetEv;destruct(is_valid_value _ _ _ _) in SetEv;[injection SetEv as <-|discriminate SetEv].
lazymatch type of Next with evaluate(Seq ?q ?rest,?ps)=_=>destruct(seq_assignment_result _ _ _ rest ps _ _ OK Next) as (d & SetRec & Dispatch);
pose proof(reached_child _ _ _ _ _ _ V1 (seq_right_run _ _ _ _ SetRec)) as V2 end.
rewrite evaluate_eqn in SetRec;cbn [evaluate_body] in SetRec.
lazymatch type of SetRec with context[eval ?st ?e]=>destruct(eval st e) as [v|] eqn:Read in SetRec end;[|discriminate SetRec].
pose proof(record_value _ rec 8 previous v Re Prev Read) as ->.
destruct(is_valid_value _ _ _ _) in SetRec;[injection SetRec as <-|discriminate SetRec].
lazymatch type of Dispatch with evaluate(_,?ds)=(_,?z)=>exists ds,z end.
split;[exact V2|];cbn [set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;try congruence.
intros flag W;unfold has_word;cbn [set_kvar set_global set_globals locals];unfold entry;cbn [set_global set_globals set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite (Refund flag W);reflexivity.
Qed.
End Qz47a.

Module Qz47b.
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
Import Qz47a Qz50.
Lemma decl_return_reached_mem {F} root (start:state 64 F) key sh e q (s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,eval s e=Some x /\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\memory t=memory u.
Proof.
intros At E;destruct(decl_return_memory _ _ _ _ _ _ _ E) as(x & u & X & B & End).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite X in E;destruct(bool_decide _) eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
exists x,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
End Qz47b.

Module Qz47c.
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

Import Qz2be Qz7e Qz1a3 Qz2b8.




Lemma false_branch_reached {F} root(start s:state 64 F) g p q:
reached root start(If g p q)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start q s.
Proof. intros Site Test;exact(reached_child _ _ _ _ _ _ Site (branch_run g p q s _ Test)). Qed.
Lemma success_call_entered {F} root(start s t:state 64 F) child r:code s=guest_table ->has_word s(strlit "child")child ->
reached root start incorporate_success_call s ->evaluate(incorporate_success_call,s)=(r,t) ->completed r ->
reached root start(function_body guestFn_incorporate_child_on_success)(success_entry s child).
Proof.
intros C Ch At Run Done.
assert(Tick:clock s<>0).
{ intro Z;rewrite evaluate_eqn in Run;cbn [incorporate_success_call evaluate_body] in Run.
destruct(extra.OPT_MMAP _ _) in Run;[destruct(lookup_code _ _ _) as [[pc [ls rt]]|] in Run|];
try(rewrite Z in Run);injection Run as <- <-;destruct Done as [H|[v H]];discriminate H. }
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One))) by(vm_compute;reflexivity).
eapply reached_child;[exact At|eapply(called_run _ _ _ _ _ _ One);exists [ValWord child];split;[cbn [extra.OPT_MMAP eval];rewrite Ch;reflexivity|split;[unfold lookup_code;rewrite C,Fn;destruct(_ && _)%bool eqn:Ok;[reflexivity|exfalso;rewrite evaluate_eqn in Run;cbn [incorporate_success_call evaluate_body extra.OPT_MMAP eval] in Run;rewrite Ch in Run;cbn [option.OPTION_BIND Basics.compose] in Run;unfold lookup_code in Run;rewrite C,Fn,Ok in Run;injection Run as <- <-;destruct Done as[Bad|[v Bad]];discriminate Bad]|exact Tick]]].
Qed.
End Qz47c.

Module Qz47d.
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

Import Qz2be Qz7e Qz1a3 Qz2b8.
Import Qz352 Qz2f5 Qz2bf Qz2ce Qz2e4.
Definition dispatch_before_release:=match finish_dispatch with Seq p _=>p|_=>panLang.Skip end.
Example dispatch_before_release_check:keeps_key(strlit "ev")leaves_active dispatch_before_release=true.
Proof. vm_compute;reflexivity. Qed.
End Qz47d.

Module Qz47e.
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
Definition unary_statement (f:mlstring)(arg:exp 64):prog 64:=panLang.Call(Some(None,None)) f [arg].
Definition unary_entry {F}(s:state 64 F) param (w:word 64):=set_locals(FEMPTY |+ (param,ValWord w))(dec_clock s).
Lemma unary_return {F}(s t:state 64 F)f name arg w body:
FLOOKUP(code s) f=Some([(name,One)],(body,One)) ->eval s arg=Some(ValWord w) ->
evaluate(unary_statement f arg,s)=(None,t) ->
exists ret last,evaluate(body,unary_entry s name w)=(Some(panSem.Return ret),last) /\t=set_locals(locals s)last.
Proof.
intros Fn A E;rewrite evaluate_eqn in E;cbn [unary_statement evaluate_body extra.OPT_MMAP] in E;rewrite A in E;cbn [option.OPTION_BIND Basics.compose] in E.
unfold lookup_code in E;rewrite Fn in E;destruct (_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as [[r|] last] eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as <-];exists v,last;split;reflexivity.
Qed.
End Qz47e.

Module Qz47f.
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
Definition refund_if_charged : prog 64:=
If (Cmp NotEqual (Var Local(strlit "new_account_charged"))(panLang.Const(n2w 0)))
(unary_statement(strlit "credit_state_gas_refund")(panLang.Const(n2w 183600))) panLang.Skip.
Definition failed_message_arm:=match finish_dispatch with
|Seq (If _ _ (Seq (If _ yes _) _)) _=>yes|_=>panLang.Skip end.
Definition failed_message_result:=match failed_message_arm with
|Seq _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition rollback_child_call:=unary_statement(strlit "rollback_child_access")(Var Local(strlit "child")).
Example failed_message_code:failed_message_arm=Seq rollback_child_call (Seq child_merge_call (Seq refund_if_charged failed_message_result)).
Proof. reflexivity. Qed.
End Qz47f.
