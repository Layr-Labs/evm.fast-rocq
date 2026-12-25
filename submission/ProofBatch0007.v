From Candidate Require Import ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0005.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics Require ast.

Module Qze0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qzdf Qz42.
Open Scope N_scope.

(** Follow the enclosing declarations and the right side of sequences to
    the first marked statement. All preceding sequential commands must fall
    through on a returning execution, and preserve each requested local. *)
Fixpoint prefix_target (mark:prog 64->bool) (keys:list mlstring) (p:prog 64) : option (prog 64) :=
if mark p then Some p else match p with
| Dec k _ _ b | DecCall k _ _ _ b =>
if existsb (fun x=>bool_decide(x=k)) keys then None else prefix_target mark keys b
| Seq a b=>if all_returns (fun _=>false) a && forallb (fun x=>framed x a) keys
then prefix_target mark keys b else None
| _=>None end.
Definition same_slots {F} keys (s t:state 64 F) := forall k,List.In k keys ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.

Lemma unshadowed {F} keys k (s t:state 64 F) v :
existsb (fun x=>bool_decide(x=k)) keys=false ->
same_slots keys s (set_var k v (set_locals (locals s) t)).
Proof.
intros K name H;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _) as [Eq|];[|reflexivity].
subst name;assert (In:existsb (fun x=>bool_decide(x=k)) keys=true) by (apply existsb_exists;exists k;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.

(** A caller path records the evaluated prefix even if the marked suffix later raises. *)
Inductive caller_path {F} (mark:prog 64->bool) (target:prog 64) (u:state 64 F) :
prog 64 -> state 64 F -> Prop :=
| at_mark : mark target=true -> caller_path mark target u target u
| after_dec k sh e b s v : mark (Dec k sh e b)=false -> eval s e=Some v -> sh=shape_of v ->
caller_path mark target u b (set_var k v s) -> caller_path mark target u (Dec k sh e b) s
| after_seq a b s mid : mark (Seq a b)=false -> evaluate(a,s)=(None,mid) ->
caller_path mark target u b mid -> caller_path mark target u (Seq a b) s
| after_bind k sh f args q s pc ls rt v mid :
mark (DecCall k sh f args q)=false -> entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),mid) ->
shape_of v=sh -> shape_of v=rt ->
caller_path mark target u q (set_var k v (set_locals(locals s)mid)) ->
caller_path mark target u (DecCall k sh f args q) s.

Lemma checked_prefix_path {F} mark keys p target : prefix_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,caller_path mark target u p s /\ reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve [injection Q as <-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption || reflexivity]];try discriminate Q.
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval st e) as [val|] eqn:V;[|discriminate].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct (evaluate(p,_)) as [r z] eqn:Tail;injection E as -> _.
pose proof (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H);exact (unshadowed keys m st st val Keys k H).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as [No Fr].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p1,st)) as [[r|] z] eqn:A.
+ injection E as -> ->;exfalso;exact (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e H;discriminate H) _ No _ _ _ A).
+ pose proof (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) as R.
destruct (IHp2 Q _ _ _ _ _ R E) as (u & last & Path & T & Slots & Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite (Slots k H).
apply forallb_forall with (x:=k) in Fr;[exact (framed_sound _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct (existsb _ keys) eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:Look;[|discriminate].
destruct (clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [r endst] eqn:Tail;injection E as -> _.
assert (Called:entry_call st m0 l b ls rt) by (exists vs;auto).
pose proof (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) as R.
destruct (IHp Q _ _ _ _ _ R Tail) as (u & last & Path & Target & Slots & Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite (Slots k H);eapply unshadowed; eassumption.
Qed.

Lemma checked_prefix {F} mark keys p target : prefix_target mark keys p=Some target ->
forall (root:prog 64) (start s t:state 64 F) ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u /\ same_slots keys s u /\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
intros Q root start s t ret R E;destruct (checked_prefix_path _ _ _ _ Q _ _ _ _ _ R E)
as (u & last & _ & T & K & Run);exists u,last;auto.
Qed.

Lemma returning_binding {F} k sh f args q root (start s t:state 64 F) ret :
reached root start (DecCall k sh f args q) s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls (dec_clock s)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q (set_var k val (set_locals(locals s)z)) /\
evaluate(q,set_var k val (set_locals(locals s)z))=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(q,_)) as [r last] eqn:Tail;injection E as -> _.
assert (Entry:entry_call s f args b ls rt) by (exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact Tail].
Qed.
Lemma returning_declaration {F} k sh e q root (start s t:state 64 F) ret :
reached root start (Dec k sh e q) s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q (set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct (bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct (evaluate(q,_)) as [r last] eqn:Body;injection E as -> _.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|exact Body].
Qed.
End Qze0.

Module Qze1.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz54 Qz82 Qz55 Qz56 Qz81 Qz3 Qz5.
Open Scope N_scope.
Section Effects.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Definition preserves_cell p := forall s t r,reached root start p s ->
evaluate(p,s)=(r,t) -> memory t addr=memory s addr.
Definition cell_calls allow := forall f (vs:list(panSem.v 64)) p ls rt,allow f=true ->
lookup_code guest_table f vs=Some(p,(ls,rt)) -> preserves_cell p.
Hypothesis Code:code start=guest_table.
Lemma path_code p s:reached root start p s -> code s=guest_table.
Proof.
intros R;induction R;[exact Code|];rewrite <-IHR;destruct H;try reflexivity;
first [eapply evaluate_code_invariant;eassumption|
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact (evaluate_code_invariant _ _ _ _ E) end].
Qed.
Lemma cell_loop g b:preserves_cell b -> preserves_cell (While g b).
Proof.
intros Body s;remember (clock s) as n;revert s Heqn;induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
destruct (negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert (Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct (clock s=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B.
pose proof (Body _ _ _ (reached_child _ _ _ _ _ _ R (while_body_run _ _ _ _ G Nz C)) B) as D.
pose proof (evaluate_clock _ _ _ _ B) as L;change (clock u<=clock s-1) in L.
destruct o as [[]|];try solve [injection E as <- <-;exact D].
all:refine (eq_trans (IH (clock u) ltac:(lia) u eq_refl t r _ E) D);eapply reached_child;[exact R|eapply while_next_run;[exact G|exact Nz|exact C|exact B|auto]].
Qed.
Fixpoint effect_body (special:prog 64->bool) (writes:exp 64->exp 64->bool) (allow:mlstring->bool) (p:prog 64) :=
if special p then true else match p with
| Skip|Assign _ _ _|Primitive _ _ _|Raise _ _|panLang.Return _=>true
| Store a e=>writes a e
| Seq a b|If _ a b=>effect_body special writes allow a && effect_body special writes allow b
| While _ b|Dec _ _ _ b=>effect_body special writes allow b
| Call None f _|Call (Some(None,None)) f _|Call (Some(Some(Local,_),None)) f _=>allow f
| DecCall _ _ f _ b=>allow f && effect_body special writes allow b
| _=>false end.
Lemma checked_effect_body special writes allow:cell_calls allow ->
(forall p,special p=true -> preserves_cell p) ->
(forall a e,writes a e=true -> preserves_cell (Store a e)) ->
forall p,effect_body special writes allow p=true -> preserves_cell p.
Proof.
intros Env Special Stores p;induction p;cbn [effect_body];intros Q;
match type of Q with context[if special ?cmd then _ else _]=>destruct (special cmd) eqn:Sp;[exact (Special cmd Sp)|] end;try discriminate Q;
try solve [apply cell_loop,IHp,Q|exact (Stores _ _ Q)].
all:intros st t r R E;pose proof (path_code _ _ R) as C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct (eval st e) as [v|] eqn:V;[|injection E as <- <-;reflexivity];destruct (bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact (IHp Q _ _ _ (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V S)) B).
- destruct v;destruct (eval st e);try destruct (is_valid_value _ _ _ _);injection E as <- <-;reflexivity.
- destruct (extra.OPT_MMAP _ _);[destruct (pan_primop _ _);[destruct (is_valid_value _ _ _ _)|]|];injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in Q as [A B];destruct (evaluate(p1,st)) as [o u] eqn:L.
pose proof (IHp1 A _ _ _ (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) L) as D.
destruct o;[injection E as <- <-;exact D|];rewrite (IHp2 B _ _ _ (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L)) E);exact D.
- apply Bool.andb_true_iff in Q as [A B];destruct (eval st e) as [[[w]| | ]|] eqn:G;try solve [injection E as <- <-;reflexivity].
pose proof (reached_child _ _ _ _ _ _ R (branch_run _ p1 p2 _ _ G)) as BR.
destruct (negb _);[exact (IHp1 A _ _ _ BR E)|exact (IHp2 B _ _ _ BR E)].
- destruct o as [[[[kind key]|] [handler|]]|];try destruct kind;try discriminate Q.
all:destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
all:destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
all:destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert (Entry:entry_call st m l pc ls sh) by (exists vs;auto).
all:rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:B.
all:pose proof (Env _ _ _ _ _ Q L _ _ _ (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ Entry)) B) as D.
all:destruct o as [[]|];try solve [injection E as <- <-;exact D].
all:destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;exact D.
- apply Bool.andb_true_iff in Q as [A B].
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:V;[|injection E as <- <-;reflexivity].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0) eqn:Cl;[injection E as <- <-;reflexivity|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert (Entry:entry_call st m0 l pc ls sh) by (exists vs;auto).
rewrite C in L;destruct (evaluate(pc,_)) as [o u] eqn:Run.
pose proof (Env _ _ _ _ _ A L _ _ _ (reached_child _ _ _ _ _ _ R (bound_run _ _ _ _ _ _ _ _ _ Entry)) Run) as D.
destruct o as [[]|];try solve [injection E as <- <-;exact D].
destruct (_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(p,_)) as [o z] eqn:Body;injection E as <- <-.
exact (eq_trans (IHp B _ _ _ (reached_child _ _ _ _ _ _ R (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)) Body) D).
- destruct (FLOOKUP _ _),(eval st e);try solve [injection E as <- <-;reflexivity];destruct (_ && _)%bool;injection E as <- <-;reflexivity.
- destruct (eval st e);[destruct (_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition cell_body:=effect_body (fun _=>false).




End Effects.

Import Qze0.
Fixpoint checked_to_mark (mark:prog 64->bool) allow (p:prog 64) :=
if mark p then true else match p with
| Seq a b=>arithmetic_body allow a && checked_to_mark mark allow b
| Dec _ _ _ b=>checked_to_mark mark allow b
| DecCall _ _ f _ b=>allow f && checked_to_mark mark allow b
| _=>false end.
End Qze1.

Module ProtectedGlobal.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz1 Qz4e.
Open Scope N_scope.
Import Qz55 Qz56 Qz3.
Import Ast.
Import Qz54.
Section ProtectedGlobal.
Variable key:mlstring.
Definition global_call {F} f := forall (vs:list (panSem.v 64)) pc ls sh,lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall (s t:state 64 F) r, code s=guest_table -> evaluate(pc,s)=(r,t) -> FLOOKUP(globals t) key=FLOOKUP(globals s) key.
Definition global_env {F} allow := forall f,allow f=true -> @global_call F f.
Definition elementary_global_frame (p:prog 64) := match p with
| Assign Global dst _=>bool_decide(dst<>key)
| panLang.Break|panLang.Continue|ShMemStore _ _ _|ExtCall _ _ _ _ _|Skip|Assign Local _ _|Store _ _|Store32 _ _|StoreByte _ _|panLang.Return _|Raise _ _ =>true | _=>false end.
Fixpoint globals_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>globals_check allow a && globals_check allow b
| While _ b|Dec _ _ _ b=>globals_check allow b
| DecCall _ _ f _ b=>allow f && globals_check allow b
| panLang.Call (Some(None,None)) f _=>allow f
| _=>elementary_global_frame p end.
Definition global_frame {F} p := forall (s t:state 64 F) r,code s=guest_table ->
evaluate(p,s)=(r,t) -> FLOOKUP(globals t) key=FLOOKUP(globals s) key.
Local Opaque guest_table evaluate.
Lemma elementary_globals {F} p : elementary_global_frame p=true -> @global_frame F p.
Proof.
destruct p;intro Check;cbn [elementary_global_frame] in Check;try discriminate Check;
try match type of Check with (match ?k with Local=>_ | Global=>_ end)=_=>destruct k end;
intros st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
unfold sh_mem_store in E;
repeat first [solve [injection E as <- <-;reflexivity]|
solve [injection E as <- <-;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;apply bool_decide_spec in Check;destruct (decide _);congruence]|
match type of E with context [match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma while_keeps_global {F} g b:@global_frame F b -> @global_frame F (While g b).
Proof. exact (@while_preserves_observation F _ (fun s=>FLOOKUP(globals s)key) g b). Qed.
Lemma globals_check_sound {F} allow : @global_env F allow -> forall p,globals_check allow p=true -> @global_frame F p.
Proof.
intros Env p;induction p;cbn [globals_check];try apply elementary_globals;try (intro Q;apply while_keeps_global,IHp,Q).
all:intros Check st t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;reflexivity];destruct (bool_decide _);[|injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?x)=_=>exact (IHp Check x _ _ C B) end.
- apply Bool.andb_true_iff in Check as [L R];destruct (evaluate(p1,st)) as [[res|] u] eqn:B;
[injection E as <- <-;exact (IHp1 L _ _ _ C B)|].
rewrite (IHp2 R _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) E);exact (IHp1 L _ _ _ C B).
- apply Bool.andb_true_iff in Check as [L R];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity].
destruct (negb _);[exact (IHp1 L _ _ _ C E)|exact (IHp2 R _ _ _ C E)].
- destruct o as [[[dst|][handler|]]|];try (cbn [elementary_global_frame] in Check;discriminate Check).
destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];
pose proof (Env _ Check _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try destruct (negb _);injection E as <- <-;exact G.
- apply Bool.andb_true_iff in Check as [Cf Cp];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];rewrite C in E;
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct (clock st=?0);[injection E as <- <-;reflexivity|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];pose proof (Env _ Cf _ _ _ _ L (set_locals ls (dec_clock st)) _ _ C B) as G;
try solve [injection E as <- <-;exact G].
destruct (_ && _)%bool;[|injection E as <- <-;exact G];destruct (evaluate(p,_)) as [o z] eqn:T;injection E as <- <-.
match type of T with evaluate(_,?x)=_=>exact (eq_trans (IHp Cp x _ _ (eq_trans (evaluate_code_invariant _ _ _ _ B) C) T) G) end.
Qed.

End ProtectedGlobal.
Fixpoint routine_keeps_global key (depth:nat) (f:mlstring):bool:=
match depth with O=>false | S d=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>globals_check key (routine_keeps_global key d) p |None=>false end end.
Local Opaque guest_table evaluate.
Lemma routine_keeps_global_sound {F} key depth:@global_env key F (routine_keeps_global key depth).
Proof.
induction depth;intros f H;[discriminate H|].
cbn [routine_keeps_global] in H;destruct (FLOOKUP guest_table f) as [[args [b sh]]|] eqn:Fn;[|discriminate H].
intros vs pc ls rt L;unfold lookup_code in L;rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact (globals_check_sound key _ IHdepth b H).
Qed.
End ProtectedGlobal.

Module Qze3.
Import Base.
Import panSem.
Import Qz81.
Lemma reached_trans {F} root (start:state 64 F) p s q t :
reached root start p s -> reached p s q t -> reached root start q t.
Proof. intros Head Tail;induction Tail;[exact Head|eapply reached_child;eassumption]. Qed.
End Qze3.

Module Qze4.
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
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.
Import Qz8c Qz48.
Definition select_word smaller (a b:word 64) :=
if (if smaller:bool then w2n a <? w2n b else w2n b <? w2n a) then a else b.
Lemma guest_select_body {F} (smaller:bool) (s:state 64 F) a b :
has_word s (strlit "a") a -> has_word s (strlit "b") b ->
checks s (function_body (if smaller then guestFn_min else guestFn_max)) (fun _=>False) (fun v=>v=ValWord(select_word smaller a b)).
Proof.
intros A B;destruct smaller;unfold function_body,select_word;cbn [guestFn_min guestFn_max body];apply checks_seq,checks_if.
all: try (intros w G nz;apply checks_ret;intros v V;change (FLOOKUP (locals s) (strlit "a")=Some v) in V;rewrite A in V;injection V as <-).
all: try (intro G;apply checks_skip,checks_ret;intros v V;change (FLOOKUP (locals s) (strlit "b")=Some v) in V;rewrite B in V;injection V as <-).
all: cbn [eval] in G;rewrite A,B in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;
match type of G with context [if ?c then _ else _]=>destruct c end;try reflexivity;try discriminate G;injection G as <-;contradiction.
Qed.
Definition select_name smaller := strlit (if smaller:bool then "min" else "max").
Lemma select_lookup smaller : FLOOKUP guest_table (select_name smaller)=
Some ([(strlit "a",One);(strlit "b",One)],(function_body (if smaller then guestFn_min else guestFn_max),One)).
Proof. destruct smaller;vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma guest_select {F} smaller a b pc ls sh (s t:state 64 F) value :
lookup_code guest_table (select_name smaller) [ValWord a;ValWord b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),t) -> value=ValWord(select_word smaller a b).
Proof.
intros L E;unfold lookup_code in L;rewrite select_lookup in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set (entry:=st) in * end.
refine (guest_select_body smaller entry _ _ _ _ _ _ E).
- change (FLOOKUP (FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
- change (FLOOKUP (FEMPTY |+ (strlit "a",ValWord a) |+ (strlit "b",ValWord b)) (strlit "b")=Some(ValWord b));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma selected_nat smaller a b : w2n(select_word smaller a b)=
(if smaller then N.min else N.max) (w2n a) (w2n b).
Proof. destruct smaller;unfold select_word;[destruct (N.ltb_spec (w2n a) (w2n b))|destruct (N.ltb_spec (w2n b) (w2n a))];lia. Qed.

Definition tx_gas_load : exp 64 := panLang.Load One (increment (strlit "tx") (n2w 144)).
Lemma checked_transaction_admission {F} (s t:state 64 F) limit regular state_gas requested value :
code s=guest_table ->
eval s (gas_load (strlit "be") 8)=Some(ValWord limit) ->
eval s (gas_load (strlit "bo") 0)=Some(ValWord regular) ->
eval s (gas_load (strlit "bo") 8)=Some(ValWord state_gas) ->
eval s tx_gas_load=Some(ValWord requested) ->
w2n regular<=w2n limit -> w2n state_gas<=w2n limit ->
evaluate(function_body guestFn_check_transaction,s)=(Some(panSem.Return value),t) ->
N.min 16777216 (w2n requested)+w2n regular<=w2n limit /\ w2n requested+w2n state_gas<=w2n limit.
Proof.
intros C Limit Reg State Req ROk SOk E;unfold function_body in E;cbn [guestFn_check_transaction body] in E.
Ltac peel E v V := let u:=fresh "u" in let Body:=fresh "Body" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & V & Body & _);clear E;rename Body into E.
peel E x X;change (eval s (gas_load (strlit "be") 8)=Some x) in X;rewrite Limit in X;injection X as <-.
peel E r R;peel E sg Sgas;peel E blob Bl;peel E gas G.
Ltac gas_difference V key limit H :=
match type of V with eval ?st (Op Sub [Var Local ?var;?ld])=Some ?v=>
assert (Loaded:eval st ld=Some(ValWord key)) by exact H;
assert (Block:eval st (Var Local var)=Some(ValWord limit)) by (cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
let expr:=fresh in let ex:=fresh in remember ld as expr in Loaded,V;remember (Var Local var:exp 64) as ex in Block,V;cbn [eval extra.OPT_MMAP] in V;rewrite Loaded,Block in V;
change (Some(ValWord(limit-key)%w)=Some v) in V;injection V as <-;clear Loaded Block end.
gas_difference R regular limit Reg;gas_difference Sgas state_gas limit State.
assert (Arg:eval s tx_gas_load=Some gas).
{ unfold tx_gas_load,increment in G|-*;cbn [eval extra.OPT_MMAP set_var set_locals locals] in G|-*;rewrite !FLOOKUP_UPDATE in G;exact G. }
rewrite Req in Arg;injection Arg as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & capped & z & final & Args & Look & Call & Body & _).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite C in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof (guest_select true (n2w 16777216) requested _ _ _ st z capped Look Call) as -> end.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (Regular & Continue).
destruct (after_raise_guard _ _ _ _ _ _ _ Continue) as (Storage & _).
Ltac budget_comparison H := let Bound:=fresh "Bound" in
destruct (cmp_lower_false _ _ _ H) as (? & ? & Left & Right & Bound);
cbn [eval set_var set_locals locals] in Left,Right;repeat rewrite FLOOKUP_UPDATE in Left,Right;cbn in Left,Right;injection Left as <-;injection Right as <-.
budget_comparison Regular;budget_comparison Storage.
rewrite selected_nat in *.
rewrite word_sub_w2n in * by (apply WORD_LS;assumption).
change (w2n (n2w 16777216:word 64)) with 16777216 in *;lia.
Qed.
End Qze4.

Module Qze5.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qze4 Qz1 Qz5 Qz3.
Open Scope N_scope.

Fixpoint bindings_named (key:mlstring) (p:prog 64) : list (mlstring * list (exp 64)) :=
match p with
| Seq a b|If _ a b=>bindings_named key a ++ bindings_named key b
| Dec _ _ _ b|While _ b=>bindings_named key b
| panLang.Call (Some (_,Some(_,(_,b)))) _ _=>bindings_named key b
| DecCall k _ f es b=>if decide(k=key) then (f,es)::bindings_named key b else bindings_named key b
| _=>[] end.

Definition regular_args : list (exp 64) :=
[Op Sub [Var Local (strlit "used_before_refund");Var Local (strlit "tx_state_gas_nat")];
RField 2 (Var Local (strlit "intrinsic"))].






(** Rows carry the evaluations of the maximum that the guest uses to
    accumulate regular gas. The four totals are pre-refund gas, its
    non-state portion, regular gas charged, and state gas charged. *)
Inductive gas_rows {F} : N -> N -> N -> N -> Prop :=
| no_charges : gas_rows 0 0 0 0
| add_charge (s t:state 64 F) before state_gas floor args p ls sh charged gross work regular storage :
has_word s (strlit "used_before_refund") before ->
has_word s (strlit "tx_state_gas_nat") state_gas ->
eval s (RField 2 (Var Local (strlit "intrinsic")))=Some(ValWord floor) ->
extra.OPT_MMAP (eval s) regular_args=Some args ->
lookup_code guest_table (strlit "max") args=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls (dec_clock s))=(Some(panSem.Return (ValWord charged)),t) ->
gas_rows gross work regular storage ->
gas_rows (w2n before+gross) ((w2n before-w2n state_gas)+work)
(w2n charged+regular) (w2n state_gas+storage).
End Qze5.

Module Qze6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz1 Qz67 Qz8c Qz50 Qz68 Qz5c Qz4d Qze4 Qze5 Qz51 Qzd4 Qz55 Qz56.
Open Scope N_scope.

Definition accumulate offset key :=
Store (gas_addr (strlit "bo") offset) (Op Add [gas_load (strlit "bo") offset; Var Local key]).



Fixpoint find_binding (key:mlstring) (p:prog 64) : option (prog 64) :=
match p with
| DecCall k _ _ _ b=>if decide(k=key) then Some p else find_binding key b
| Dec _ _ _ b | Seq _ b=>find_binding key b
| _=>None end.













(** One evaluation supplies both the accounting row and the two updated
    hardware words, before the receipt and log routines execute. *)
End Qze6.

Module Qze7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qze4 Qz3 Qz5 Qz81 Qze6.
Open Scope N_scope.

Definition loc k : exp 64 := Var Local (strlit k).
Definition sub x y : exp 64 := Op Sub [x;y].
Definition split_launch tail :=
Dec (strlit "execution_gas") One (sub (loc "gas") (loc "intrinsic_gas"))
(Dec (strlit "regular_budget") One (sub (Const(n2w 16777216)) (RField 0 (loc "intrinsic")))
(DecCall (strlit "mgas") One (strlit "min") [loc "regular_budget";loc "execution_gas"]
(Dec (strlit "reservoir") One (sub (loc "execution_gas") (loc "mgas")) tail))).
Definition launch_tail := match find_binding (strlit "mgas") (function_body guestFn_process_transaction) with
| Some(DecCall _ _ _ _ (Dec _ _ _ tail))=>tail | _=>Skip end.
Fixpoint declaration_named (key:mlstring) (p:prog 64) : option (prog 64) :=
match p with Dec k _ _ b=>if decide(k=key) then Some p else declaration_named key b
| DecCall _ _ _ _ b|Seq _ b=>declaration_named key b | _=>None end.



Lemma min_execution {F} (s:state 64 F) a b :
has_word s (strlit "a") a -> has_word s (strlit "b") b ->
evaluate(function_body guestFn_min,s)=(Some(panSem.Return(ValWord(select_word true a b))),empty_locals s).
Proof.
intros A B;unfold function_body;cbn [guestFn_min body].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite A,B.
cbn [ValWord word_cmp];rewrite word_lo_w2n;unfold select_word.
destruct (w2n a <? w2n b);cbn;rewrite ?A,?B;reflexivity.
Qed.

Definition regular_start (gas intrinsic regular:word 64) :=
select_word true (n2w 16777216-regular)%w (gas-intrinsic)%w.
Definition bank_start (gas intrinsic regular:word 64) :=
((gas-intrinsic)-regular_start gas intrinsic regular)%w.



(** Entering the tail is independent of how that tail eventually exits. *)
Theorem reached_split {F} (s:state 64 F) tail gas intrinsic regular :
code s=guest_table -> clock s<>0 -> has_word s (strlit "gas") gas ->
has_word s (strlit "intrinsic_gas") intrinsic ->
eval s (RField 0 (loc "intrinsic"))=Some(ValWord regular) ->
exists u,reached (split_launch tail) s tail u /\
has_word u (strlit "mgas") (regular_start gas intrinsic regular) /\
has_word u (strlit "reservoir") (bank_start gas intrinsic regular).
Proof.
intros C Clock G I Reg.
set (exec:=(gas-intrinsic)%w).
set (budget:=(n2w 16777216-regular)%w).
set (s1:=set_var (strlit "execution_gas") (ValWord exec) s).
set (s2:=set_var (strlit "regular_budget") (ValWord budget) s1).
set (ls:=FEMPTY |+ (strlit "a",ValWord budget) |+ (strlit "b",ValWord exec)).
set (entry:=set_locals ls (dec_clock s2)).
set (s3:=set_var (strlit "mgas") (ValWord(regular_start gas intrinsic regular)) (set_locals (locals s2) (empty_locals entry))).
set (s4:=set_var (strlit "reservoir") (ValWord(bank_start gas intrinsic regular)) s3).
assert (Exec:eval s (sub (loc "gas") (loc "intrinsic_gas"))=Some(ValWord exec))
by (cbn [sub loc eval extra.OPT_MMAP];rewrite G,I;reflexivity).
assert (R:eval s1 (RField 0 (loc "intrinsic"))=Some(ValWord regular)).
{ unfold loc,s1;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Reg. }
assert (Budget:eval s1 (sub (Const(n2w 16777216)) (RField 0 (loc "intrinsic")))=Some(ValWord budget)).
{ remember (RField 0 (loc "intrinsic")) as e in R|-*;cbn [sub eval extra.OPT_MMAP];rewrite R;reflexivity. }
assert (Args:extra.OPT_MMAP (eval s2) [loc "regular_budget";loc "execution_gas"]=Some[ValWord budget;ValWord exec])
by (unfold s2,s1,loc;cbn [extra.OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Call:entry_call s2 (strlit "min") [loc "regular_budget";loc "execution_gas"] (function_body guestFn_min) ls One).
{ exists [ValWord budget;ValWord exec];split;[exact Args|];split;[|exact Clock].
unfold lookup_code;change (code s2) with (code s);change (strlit "min") with (select_name true);rewrite C,(select_lookup true);match goal with |-context [bool_decide ?P]=>assert (Yes:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite Yes end;reflexivity. }
assert (Run:evaluate(function_body guestFn_min,entry)=
(Some(panSem.Return(ValWord(regular_start gas intrinsic regular))),empty_locals entry)).
{ apply min_execution;unfold has_word,entry,ls;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert (Bank:eval s3 (sub (loc "execution_gas") (loc "mgas"))=Some(ValWord(bank_start gas intrinsic regular)))
by (unfold s3,s2,s1;cbn [sub loc eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
exists s4;split.
- unfold split_launch; eapply reached_child;[|exact (dec_run _ _ _ tail s3 _ Bank eq_refl)].
eapply reached_child;[|exact (continuation_run _ _ _ _ _ s2 _ ls _ _ _ Call Run eq_refl eq_refl)].
eapply reached_child;[|exact (dec_run _ _ _ _ s1 _ Budget eq_refl)].
eapply reached_child;[apply reached_root|exact (dec_run _ _ _ _ s _ Exec eq_refl)].
- unfold has_word,s4,s3;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qze7.

Module Qze8.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Definition msg_gas_tail := match function_body guestFn_calculate_message_call_gas with
| DecCall _ _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ tail))))=>tail
| _=>panLang.Skip end.
Definition forward_pair := panLang.Return (panLang.RStruct
[Op Add [Var Local (strlit "g");Var Local (strlit "extra_gas")];
Op Add [Var Local (strlit "g");Var Local (strlit "stipend")]]):prog 64.
Lemma forward_pair_result {F} (s t:state 64 F) g extra stipend out :
has_word s (strlit "g") g -> has_word s (strlit "extra_gas") extra ->
has_word s (strlit "stipend") stipend ->
evaluate(forward_pair,s)=(Some(panSem.Return out),t) ->
out=panSem.RStruct [ValWord(g+extra)%w;ValWord(g+stipend)%w].
Proof.
intros G E S Run;apply returned_expression in Run;cbn [eval extra.OPT_MMAP] in Run;rewrite !G,E,S in Run.
change (Some(panSem.RStruct [ValWord(g+(extra+n2w 0))%w;ValWord(g+(stipend+n2w 0))%w])=Some out) in Run.
rewrite !(proj1 WORD_ADD_0) in Run;congruence.
Qed.
Ltac msg_locals := unfold has_word in *;cbn [set_var set_locals locals];
repeat rewrite FLOOKUP_UPDATE;cbn;assumption || reflexivity.
Lemma clamp_pair {F} (s t:state 64 F) g mx stipend out :
has_word s (strlit "g") g -> has_word s (strlit "mx") mx ->
has_word s (strlit "extra_gas") (n2w 0) -> has_word s (strlit "stipend") stipend ->
evaluate(Seq (If (Cmp Lower (Var Local (strlit "mx")) (Var Local (strlit "g")))
(Assign Local (strlit "g") (Var Local (strlit "mx"))) panLang.Skip) forward_pair,s)=(Some(panSem.Return out),t) ->
let f:=if w2n mx <? w2n g then mx else g in out=panSem.RStruct [ValWord f;ValWord(f+stipend)%w].
Proof.
intros G M Z S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body eval] in Run;rewrite M,G in Run.
cbn [ValWord word_cmp] in Run;rewrite word_lo_w2n in Run;destruct (w2n mx <? w2n g).
- change (bool_decide(n2w 1=n2w 0:>word 64)) with false in Run.
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run;rewrite M in Run.
destruct (is_valid_value _ _ _ _) in Run;[|discriminate Run].
pose proof (forward_pair_result (set_var (strlit "g") (ValWord mx) s) t mx (n2w 0) stipend out ltac:(msg_locals) ltac:(msg_locals) ltac:(msg_locals) Run) as H;rewrite (proj1 WORD_ADD_0) in H;exact H.
- change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Run.
rewrite (evaluate_eqn panLang.Skip) in Run;pose proof (forward_pair_result _ _ _ _ _ _ G Z S Run) as H;rewrite (proj1 WORD_ADD_0) in H;exact H.
Qed.

Theorem msg_gas_tail_result {F} (s t:state 64 F) left request stipend out :
has_word s (strlit "gas_left") left -> has_word s (strlit "gas") request ->
has_word s (strlit "stipend") stipend -> has_word s (strlit "extra_gas") (n2w 0) ->
has_word s (strlit "memory_cost") (n2w 0) ->
evaluate(msg_gas_tail,s)=(Some(panSem.Return out),t) ->
exists f,out=panSem.RStruct [ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min (w2n request) (w2n left-w2n left/64).
Proof.
intros L R S X M E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (avail & u & A & Tail & _).
cbn [eval extra.OPT_MMAP] in A;rewrite L,M,X in A.
change (Some(ValWord((left-n2w 0)-n2w 0)%w)=Some avail) in A.
assert (sub0:forall w:word 64,(w-n2w 0)%w=w) by (intro w;Galette.cakeml.compiler.backend.proofs.stack_removeProof.wring).
rewrite !sub0 in A;injection A as <-.
set (st:=set_var (strlit "avail") (ValWord left) s) in *.
assert (Av:has_word st (strlit "avail") left) by (unfold st;msg_locals).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (mx & v & B & Next & _).
cbn [eval extra.OPT_MMAP] in B;rewrite !Av in B.
change (Some(ValWord(left-word_lsr left 6)%w)=Some mx) in B;injection B as <-.
set (limit:=(left-word_lsr left 6)%w) in *.
set (st':=set_var (strlit "mx") (ValWord limit) st) in *.
assert (Rq:has_word st' (strlit "gas") request) by (unfold st',st;msg_locals).
destruct (returned_decl _ _ _ _ _ _ _ Next) as (g & z & Val & Run & _).
change (FLOOKUP (locals st') (strlit "gas")=Some g) in Val;rewrite Rq in Val;injection Val as <-.
set (entry:=set_var (strlit "g") (ValWord request) st') in *.
pose proof (clamp_pair entry z request limit stipend out ltac:(unfold entry,st',st;msg_locals)
ltac:(unfold entry,st',st;msg_locals) ltac:(unfold entry,st',st;msg_locals) ltac:(unfold entry,st',st;msg_locals) Run) as Result.
assert (Bound:w2n limit=w2n left-w2n left/64).
{ unfold limit;rewrite word_sub_w2n;[rewrite w2n_lsr;reflexivity|].
apply WORD_LS;rewrite w2n_lsr;change (w2n left/64<=w2n left);apply N.div_le_upper_bound;lia. }
destruct (N.ltb_spec (w2n limit) (w2n request));[exists limit|exists request];split;try exact Result;lia.
Qed.
End Qze8.

Module Qze9.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qze8.
Lemma zero_add_sat {F} (s t:state 64 F) out :
has_word s (strlit "a") (n2w 0) -> has_word s (strlit "b") (n2w 0) ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros A B E;destruct (returned_decl _ _ _ _ _ _ _ E) as (sum & u & V & Run & _).
cbn [eval extra.OPT_MMAP] in V;rewrite A,B in V;change (Some(ValWord(n2w 0))=Some sum) in V;injection V as <-.
set (entry:=set_var (strlit "s") (ValWord(n2w 0)) s) in *.
assert (S:has_word entry (strlit "s") (n2w 0)) by (unfold entry;msg_locals).
assert (X:has_word entry (strlit "a") (n2w 0)) by (unfold entry;msg_locals).
assert (G:eval entry (Cmp Lower (Var Local (strlit "s")) (Var Local (strlit "a")))=Some(ValWord(n2w 0))) by (cbn [eval];rewrite S,X;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as Tail.
change (evaluate(panLang.Return (Var Local (strlit "s")),entry)=(Some(panSem.Return out),u)) in Tail.
apply returned_expression in Tail;change (FLOOKUP (locals entry) (strlit "s")=Some out) in Tail;rewrite S in Tail;congruence.
Qed.
Definition msg_need :=match function_body guestFn_calculate_message_call_gas with
| DecCall _ _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition forwarded (request left stipend:word 64) out :=
exists f:word 64,out=panSem.RStruct [ValWord f;ValWord(f+stipend)%w] /\
w2n f=N.min (w2n request) (w2n left-w2n left/64).
Lemma msg_need_result {F} (s t:state 64 F) left request stipend out :
code s=guest_table -> has_word s (strlit "gas_left") left -> has_word s (strlit "gas") request ->
has_word s (strlit "stipend") stipend -> has_word s (strlit "extra_gas") (n2w 0) ->
has_word s (strlit "memory_cost") (n2w 0) ->
evaluate(msg_need,s)=(Some(panSem.Return out),t) -> forwarded request left stipend out.
Proof.
intros C L R S X M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & mid & z & Args & D & Call & Tail & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite X,M in Args;injection Args as <-.
assert (Found:FLOOKUP guest_table (strlit "add_sat")=Some ([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>pose proof (zero_add_sat entry mid val ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Call) as -> end.
set (entry:=set_var (strlit "need") (ValWord(n2w 0)) (set_locals (locals s) mid)) in *.
assert (Need:has_word entry (strlit "need") (n2w 0)) by (unfold entry;msg_locals).
assert (Gl:has_word entry (strlit "gas_left") left) by (unfold entry;msg_locals).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail.
rewrite (evaluate_eqn (If _ _ _)) in Tail;cbn [evaluate_body eval] in Tail;rewrite Gl,Need in Tail.
cbn [ValWord word_cmp] in Tail;rewrite word_lo_w2n in Tail;change (w2n (n2w 0:word 64)) with 0 in Tail.
assert (Z:(w2n left <? 0)=false) by (apply N.ltb_ge;lia);rewrite Z in Tail;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Tail.
rewrite (evaluate_eqn panLang.Skip) in Tail.
exact (msg_gas_tail_result entry z left request stipend out Gl ltac:(unfold entry;msg_locals) ltac:(unfold entry;msg_locals) ltac:(unfold entry;msg_locals) ltac:(unfold entry;msg_locals) Tail).
Qed.


Definition zero_value := panSem.RStruct [ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0);ValWord(n2w 0)] : v 64.
Lemma zero_value_test {F} (s t:state 64 F) out :
FLOOKUP (locals s) (strlit "a")=Some zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 1).
Proof.
intros V E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv [function_body guestFn_u256_is_zero body] in p in
lazymatch form with Seq (If ?g _ _) _=>assert (G:eval s g=Some(ValWord(n2w 1))) by (cbn [eval extra.OPT_MMAP];rewrite !V;reflexivity) end end.
pose proof (guard_return _ _ _ _ _ _ _ G E) as B;change (Some(ValWord(n2w 1))=Some out) in B;congruence.
Qed.
Lemma static_value_result {F} (s mid:state 64 F) args pc ls rt val :
code s=guest_table -> FLOOKUP (locals s) (strlit "value")=Some zero_value ->
extra.OPT_MMAP (eval s) [Var Local (strlit "value")]=Some args ->
lookup_code (code s) (strlit "u256_is_zero") args=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return val),mid) -> val=ValWord(n2w 1).
Proof.
intros C V A D E;cbn [extra.OPT_MMAP eval] in A;rewrite V in A;injection A as <-.
assert (Found:FLOOKUP guest_table (strlit "u256_is_zero")=Some ([(strlit "a",Comb [One;One;One;One])],(function_body guestFn_u256_is_zero,One))) by (vm_compute;reflexivity).
unfold lookup_code in D;rewrite C,Found in D;destruct (_ && _)%bool;[injection D as <- <- <-|discriminate D].
match type of E with evaluate(_,?entry)=_=>exact (zero_value_test entry mid val ltac:(vm_compute;reflexivity) E) end.
Qed.
Theorem calculate_message_gas_stipend {F} (s t:state 64 F) left request out :
code s=guest_table -> has_word s (strlit "gas_left") left -> has_word s (strlit "gas") request ->
has_word s (strlit "extra_gas") (n2w 0) -> has_word s (strlit "memory_cost") (n2w 0) ->
evaluate(function_body guestFn_calculate_message_call_gas,s)=(Some(panSem.Return out),t) ->
exists stipend, (stipend=n2w 0 \/ stipend=n2w 2300) /\ (FLOOKUP (locals s) (strlit "value")=Some zero_value -> stipend=n2w 0) /\ forwarded request left stipend out.
Proof.
intros C L R X M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & mid & z & Args & Found & Call & Tail & _).
pose proof (fun Z=>static_value_result s mid args pc ls rt val C Z Args Found Call) as Static.
pose proof (evaluate_code_invariant _ _ _ _ Call) as Cm;change (code mid=code s) in Cm.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (ini & u & [= <-] & Run & _).
set (vst:=set_var (strlit "vz") val (set_locals (locals s) mid)) in *.
set (st:=set_var (strlit "stipend") (ValWord(n2w 0)) vst) in *.
assert (V:FLOOKUP (locals st) (strlit "vz")=Some val) by (unfold st,vst;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body eval] in Run;rewrite V in Run.
destruct val as [[w]| |];try discriminate Run.
cbn [ValWord word_cmp] in Run;destruct (bool_decide (w=n2w 0)) eqn:Vz.
- change (bool_decide(n2w 1=n2w 0:>word 64)) with false in Run.
rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct (is_valid_value _ _ _ _) in Run;[|discriminate Run].
exists (n2w 2300);split;[right;reflexivity|];split.
{ intro Z;specialize (Static Z);injection Static as ->;discriminate Vz. }
refine (msg_need_result _ u left request (n2w 2300) out _ _ _ _ _ _ Run);
first [exact (eq_trans Cm C)|unfold st,vst;cbn [set_kvar];msg_locals].
- change (bool_decide(n2w 0=n2w 0:>word 64)) with true in Run.
rewrite (evaluate_eqn panLang.Skip) in Run;exists (n2w 0);split;[left;reflexivity|];split;[reflexivity|].
refine (msg_need_result st u left request (n2w 0) out _ _ _ _ _ _ Run);
first [exact (eq_trans Cm C)|unfold st,vst;msg_locals].
Qed.
End Qze9.

Module Qzea.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qze9 Qze8.
Lemma word_or_zero (a b:word 64) : word_or a b=n2w 0 -> a=n2w 0 /\ b=n2w 0.
Proof.
intro E;apply (f_equal w2n) in E;unfold word_or in E;rewrite w2n_n2w in E;change (w2n(n2w 0:word 64)) with 0 in E.
assert (log_bound:forall w:word 64,N.log2(w2n w)<64).
{ intro w;pose proof (w2n_lt w) as B;change (w2n w<2^64) in B;destruct (N.eq_dec (w2n w) 0) as [->|nz];[reflexivity|apply (proj1 (N.log2_lt_pow2 (w2n w) 64 ltac:(lia)));exact B]. }
rewrite N.mod_small in E by (change (N.lor (w2n a) (w2n b)<2^64);
destruct (N.eq_dec (N.lor (w2n a) (w2n b)) 0) as [->|nz];[reflexivity|apply (proj2 (N.log2_lt_pow2 (N.lor (w2n a) (w2n b)) 64 ltac:(lia)));rewrite N.log2_lor;pose proof (log_bound a);pose proof (log_bound b);lia]).
apply N.lor_eq_0_iff in E as [A B];split;[rewrite <- (n2w_w2n a),A|rewrite <- (n2w_w2n b),B];reflexivity.
Qed.
Definition call_value (a b c d:word 64) := panSem.RStruct [ValWord a;ValWord b;ValWord c;ValWord d].
Lemma nonzero_test {F} (s t:state 64 F) a b c d out :
FLOOKUP (locals s) (strlit "a")=Some(call_value a b c d) -> call_value a b c d<>zero_value ->
evaluate(function_body guestFn_u256_is_zero,s)=(Some(panSem.Return out),t) -> out=ValWord(n2w 0).
Proof.
intros V nz E;match type of E with evaluate(?p,_)=_=>let form:=eval cbv [function_body guestFn_u256_is_zero body] in p in
lazymatch form with Seq (If ?g _ _) _=>assert (G:eval s g=Some(ValWord(n2w 0))) end end.
{ cbn [eval extra.OPT_MMAP];rewrite !V.
change (Some(ValWord (if bool_decide (word_or a (word_or b (word_or c (word_or d (n2w 0))))=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 0))).
destruct (bool_decide _) eqn:Z;[|reflexivity];apply bool_decide_spec in Z.
apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> Z];apply word_or_zero in Z as [-> _];contradiction nz;reflexivity. }
pose proof (guard_return _ _ _ _ _ _ _ G E) as Tail;change (evaluate(panLang.Return (panLang.Const(n2w 0)),s)=(Some(panSem.Return out),t)) in Tail.
apply returned_expression in Tail;injection Tail as <-;reflexivity.
Qed.
End Qzea.

Module Qzeb.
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
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.
Import Qz8c Qz2b Qzc Qz10 Qz86.
Import Classical.
Local Opaque guest_table.
Lemma literal_call_then_return {F} f arg pc ls sh rest (s t:state 64 F) value :
code s=guest_table ->
lookup_code guest_table f [ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq (panLang.Call (Some(None,None)) f [Const arg]) rest,s)=(Some(panSem.Return value),t) ->
exists rv u,evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return rv),u) /\
evaluate(rest,set_locals (locals s) u)=(Some(panSem.Return value),t).
Proof.
intros C L E;rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite C in E. cbn [OPTION_BIND option.OPTION_BIND] in E. rewrite L in E.
destruct (clock s=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u] eqn:B;try discriminate E;destruct r;try discriminate E.
destruct (negb _);[discriminate E|];eauto.
Qed.
Definition one_arg key := FEMPTY |+ (strlit key,ValWord (n2w 1:word 64)).
Lemma jumpdest_lookups :
lookup_code guest_table (strlit "charge_gas") [ValWord(n2w 1)]=
Some(function_body guestFn_charge_gas,(one_arg "amount",One)) /\
lookup_code guest_table (strlit "pc_add") [ValWord(n2w 1)]=
Some(function_body guestFn_pc_add,(one_arg "n",One)).
Proof.
split;unfold lookup_code.
- assert (H:FLOOKUP guest_table (strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite H. match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
- assert (H:FLOOKUP guest_table (strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One))) by (vm_compute;reflexivity).
rewrite H. match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end. reflexivity.
Qed.

Lemma pc_add_keeps_slot {F} (s t:state 64 F) ev value (offset:N) :
offset<dimword 64 -> offset<>0 ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t (ev+n2w offset)%w=memory s (ev+n2w offset)%w /\ globals t=globals s.
Proof.
intros small nonzero Ev E;unfold function_body in E;cbn [guestFn_pc_add body] in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & write & ret).
destruct (stored_value _ _ _ _ write) as [v V].
destruct (addition_inputs _ _ _ _ V) as (x & y & _ & _ & ->).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval s _ ev 0 Ev) V write) as (_ & _ & other).
destruct (store_keeps_bindings _ _ _ _ write) as [_ G].
rewrite evaluate_eqn in ret;cbn [evaluate_body eval] in ret;destruct (_<=?_) in ret;[injection ret as _ <-|discriminate ret].
split;[|exact G]. apply other;intro Eq.
pose proof (proj1 (Qz68.offset_equal ev offset 0 small ltac:(vm_compute;reflexivity)) Eq) as bad;exact (nonzero bad).
Qed.

Lemma pc_add_keeps_gas {F} (s t:state 64 F) ev value :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return value),t) ->
memory t (ev+n2w 64)%w=memory s (ev+n2w 64)%w /\ globals t=globals s.
Proof.
apply (pc_add_keeps_slot s t ev value 64);vm_compute;discriminate || reflexivity.
Qed.

Theorem jumpdest_gas_work {F} (s t:state 64 F) ev before value k :
code s=guest_table -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_op_jumpdest,s)=(Some(panSem.Return value),t) ->
source_work statement_steps (function_body guestFn_op_jumpdest) s=Some k ->
exists after, memory t (ev+n2w 64)%w=panSem.Word after /\
w2n after+1=w2n before /\ k<=54*(w2n before-w2n after).
Proof.
intros C Ev bal E W. pose proof (guest_quote_sound statement_steps 1 _ _ jumpdest_quote s k C W) as work.
unfold function_body in E;cbn [guestFn_op_jumpdest body] in E.
destruct (literal_call_then_return _ _ _ _ _ _ _ _ _ C (proj1 jumpdest_lookups) E)
as (rv & u & debit & tail).
set (entry:=set_locals (one_arg "amount") (dec_clock s)) in *.
assert (arg:has_word entry (strlit "amount") (n2w 1)) by
(unfold has_word,entry,one_arg;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (balance:eval entry (gas_load (strlit "ev") 64)=Some(ValWord before)) by exact bal.
destruct (charge_gas_debit entry u ev before (n2w 1) rv Ev arg balance debit) as (after & stored & used).
assert (G:globals u=globals entry).
{ eapply (globals_check_sound (fun _=>false));[intros f H;discriminate H| |exact C|exact debit].
reflexivity. }
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ debit) C) as Cu.
destruct (literal_call_then_return _ _ _ _ _ _ (set_locals (locals s) u) _ _ Cu (proj2 jumpdest_lookups) tail)
as (rv2 & z & advance & done).
assert (EvU:FLOOKUP (globals u) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_ =>
destruct (pc_add_keeps_gas start z ev rv2 EvU advance) as [keep _] end.
rewrite evaluate_eqn in done;cbn [evaluate_body eval] in done;destruct (_<=?_) in done;[injection done as _ <-|discriminate done].
exists after;split;[etransitivity;[exact keep|exact stored]|].
change (w2n after+1=w2n before) in used;lia.
Qed.
End Qzeb.

Module Qzec.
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
Import Qz60 Qz62 Qz66 Qz4a Qz50 Qz51 Qz65 Qz64.
Import Qz46 Qz68.
Import option.
Import Qz69 Qz55 Qz56.
Import Qz48 Qz6a Qz70 Qz6f Qz72.
Import Qz73 Qz45 Qz4c Qz4b.
Import SourceSemantics Parameters.
Import Qz52 Qz51 Qz50 Qz4d Qz63 Qz4e.
Import Qz5c Qz67.
Import GasLimit.
Import Qz8c Qz2b Qzc Qz10 Qz86.
Import Classical.
Local Opaque guest_table.
Import Qz2c Qzeb.
Definition jumpdest_leaf : prog 64 := Seq (panLang.Call (Some(None,None)) (strlit "op_jumpdest") [])
(panLang.Return (Const(n2w 0))).
Lemma jumpdest_route : dispatch_route (n2w 91) dispatcher=Some(159,Some jumpdest_leaf).
Proof. vm_compute;reflexivity. Qed.
Lemma jumpdest_lookup :
lookup_code guest_table (strlit "op_jumpdest") (@nil (panSem.v 64))=
Some(function_body guestFn_op_jumpdest,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert (H:FLOOKUP guest_table (strlit "op_jumpdest")=Some([],(function_body guestFn_op_jumpdest,One)))
by (vm_compute;reflexivity). rewrite H.
match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.
Lemma nullary_leaf_returns {F} f p (s t:state 64 F) rv :
code s=guest_table -> lookup_code guest_table f (@nil (panSem.v 64))=Some(p,(FEMPTY,One)) ->
evaluate(Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const(n2w 0))),s)=(Some(panSem.Return rv),t) ->
exists inner u,evaluate(p,set_locals FEMPTY (dec_clock s))=(Some(panSem.Return inner),u) /\ memory t=memory u /\ globals t=globals u.
Proof.
intros C L run. rewrite (evaluate_eqn (Seq _ _)) in run;cbn [evaluate_body] in run;rewrite fix_clock_evaluate in run.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in run;cbn [evaluate_body extra.OPT_MMAP] in run.
rewrite C,L in run;destruct (clock s=?0);[discriminate run|];rewrite fix_clock_evaluate in run.
destruct (evaluate(p,_)) as [[r|] u] eqn:body;try discriminate run.
destruct r;try discriminate run. destruct (negb _) in run;[discriminate run|].
rewrite evaluate_eqn in run;cbn [evaluate_body eval] in run;destruct (_<=?_) in run;[injection run as _ <-|discriminate run].
repeat eexists.
Qed.

Theorem dispatched_jumpdest_debit {F} (s t:state 64 F) ev before rv k :
code s=guest_table -> has_word s (strlit "op") (n2w 91) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps dispatcher s=Some k ->
exists after,memory t (ev+n2w 64)%w=panSem.Word after /\
w2n after+1=w2n before /\ k<=217*(w2n before-w2n after).
Proof.
intros C op Ev gas run W.
pose proof (dispatch_price_sound _ _ _ s k jumpdest_dispatch_price C op W) as cap.
destruct (dispatch_route_sound _ _ _ jumpdest_route s op) as [_ [path _]].
rewrite path in run. unfold jumpdest_leaf in run.
destruct (nullary_leaf_returns _ _ _ _ _ C jumpdest_lookup run) as (ret & u & body & memory_eq & _).
set (entry:=set_locals FEMPTY (dec_clock s)) in *.
destruct (source_work_total statement_steps (function_body guestFn_op_jumpdest) entry) as [j J].
destruct (jumpdest_gas_work entry u ev before _ j C Ev gas body J) as [after [balance [spent _]]].
exists after;rewrite memory_eq;split;[exact balance|lia].
Qed.

Definition stop_leaf : prog 64 := Seq (panLang.Call (Some(None,None)) (strlit "op_stop") [])
(panLang.Return (Const(n2w 0))).
Example stop_route : dispatch_route (n2w 0) dispatcher=Some(15,Some stop_leaf).
Proof. vm_compute;reflexivity. Qed.
Lemma stop_lookup :
lookup_code guest_table (strlit "op_stop") (@nil (panSem.v 64))=
Some(function_body guestFn_op_stop,(FEMPTY,One)).
Proof.
unfold lookup_code.
assert (H:FLOOKUP guest_table (strlit "op_stop")=Some([],(function_body guestFn_op_stop,One)))
by (vm_compute;reflexivity). rewrite H.
match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end.
reflexivity.
Qed.

Theorem dispatched_stop_halts {F} (s t:state 64 F) ev rv k :
code s=guest_table -> has_word s (strlit "op") (n2w 0) ->
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps dispatcher s=Some k ->
globals t=globals s /\ memory t (ev+n2w 104)%w=panSem.Word(n2w 0) /\ k<=43.
Proof.
intros C op Ev run W.
pose proof (dispatch_price_sound _ _ _ s k stop_dispatch_price C op W) as cap.
destruct (dispatch_route_sound _ _ _ stop_route s op) as [_ [path _]].
rewrite path in run. destruct (nullary_leaf_returns _ _ _ _ _ C stop_lookup run) as (ret & u & body & mem & globals_eq).
set (entry:=set_locals FEMPTY (dec_clock s)) in *.
unfold function_body in body;cbn [guestFn_op_stop panLang.body] in body.
destruct (return_after_store _ _ _ _ _ _ body) as (mid & flag & tail).
destruct (stored_word entry mid _ (Const (n2w 0)) _ (n2w 0) (gas_address_eval entry _ ev 104 Ev)
(eq_refl (Some (ValWord(n2w 0:word 64)))) flag) as (_ & zero & _).
destruct (store_keeps_bindings _ _ _ _ flag) as [_ G].
pose proof (eq_trans (evaluate_code_invariant _ _ _ _ flag) C) as Cmid.
destruct (literal_call_then_return _ _ _ _ _ _ mid _ _ Cmid (proj2 jumpdest_lookups) tail)
as (rv2 & z & advance & done).
assert (EvU:FLOOKUP (globals mid) (strlit "ev")=Some(ValWord ev)) by (rewrite G;exact Ev).
match type of advance with evaluate(_,?start)=_ =>
destruct (pc_add_keeps_slot start z ev rv2 104 ltac:(vm_compute;reflexivity) ltac:(discriminate) EvU advance) as [keep same] end.
rewrite evaluate_eqn in done;cbn [evaluate_body eval] in done;destruct (_<=?_) in done;[injection done as _ <-|discriminate done].
rewrite globals_eq,mem. split;[etransitivity;[exact same|exact G]|].
split;[etransitivity;[exact keep|exact zero]|exact cap].
Qed.
End Qzec.

Module Qzed.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import Qz2c Qz84 Qz2b Qzc Qz10 Qzb Qz5 Qz18 Qz1.
Open Scope N_scope.
Import Qz24 Qz3 Qz80 Qz12 Qz2d Qz25 Qz20 Qz7f Qz85.


Import Qz8c Qzeb Qzec Qzc7.
Definition nullary_leaf f : prog 64 := Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const(n2w 0))).
Definition nullary_name (p:prog 64) : option { f | p=nullary_leaf f } :=
match p as q return option {f | q=nullary_leaf f} with
| Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const w)) =>
match decide (w=n2w 0) with left H=>Some(exist _ f (f_equal (fun v=>Seq (panLang.Call (Some(None,None)) f []) (panLang.Return (Const v))) H))
|right _=>None end
| _=>None end.
Definition charge_first f (w:word 64) tail :=
Seq (panLang.Call (Some(None,None)) f [Const w]) tail.
Definition first_debit (p:prog 64) : option { wt : word 64 * prog 64 |
p=charge_first (strlit "charge_gas") (fst wt) (snd wt) } :=
match p as q return option {wt | q=charge_first (strlit "charge_gas") (fst wt) (snd wt)} with
| Seq (panLang.Call (Some(None,None)) f [Const w]) tail =>
match decide (f=strlit "charge_gas") with left H=>Some(exist _ (w,tail) (f_equal (fun name=>charge_first name w tail) H))
|right _=>None end
| _=>None end.




Lemma literal_charge_lookup (w:word 64) :
lookup_code guest_table (strlit "charge_gas") [ValWord w]=Some(function_body guestFn_charge_gas,(FEMPTY |+ (strlit "amount",ValWord w),One)).
Proof.
unfold lookup_code. assert (L:FLOOKUP guest_table (strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One))) by (vm_compute;reflexivity).
rewrite L;match goal with |- context [bool_decide ?P] => assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
End Qzed.

Module Qzee.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qz55 Qzea Qze8 Qze9 Qza1 Qzed.
Definition fee_local name : exp 64:=Var Local (strlit name).
Definition need_call (rest:prog 64) := DecCall (strlit "need") One (strlit "add_sat")
[Op Add [fee_local "access_cost";fee_local "transfer_cost"];RField 0 (fee_local "x")]
(Seq (Call (Some(None,None)) (strlit "charge_gas") [fee_local "need"]) rest).
Definition fee_region rest := Dec (strlit "transfer_cost") One (panLang.Const(n2w 0))
(Seq (If (Cmp Equal (fee_local "vz") (panLang.Const(n2w 0)))
(Assign Local (strlit "transfer_cost") (panLang.Const(n2w 11300))) panLang.Skip) (need_call rest)).
Fixpoint find_fee_region (p:prog 64) : prog 64 :=
match p with Dec key _ _ q=>if bool_decide(key=strlit "transfer_cost") then p else find_fee_region q
| DecCall _ _ _ _ q | Seq _ q=>find_fee_region q|_=>panLang.Skip end.









Definition transfer_floor (vz:word 64) : N:=if bool_decide(vz=n2w 0) then 11300 else 0.
End Qzee.

Module Qzef.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qz55 Qzea Qze8 Qze9 Qza1 Qzed.
Import Qzee Qz47.
Inductive local_info := Typed (sh:shape) | ExactWord (w:word 64) | EitherWord (a b:word 64).
Definition info_holds (i:local_info) (value:v 64) := match i with
| Typed sh=>shape_of value=sh | ExactWord w=>value=ValWord w
| EitherWord a b=>value=ValWord a \/ value=ValWord b end.
Definition matches_locals {F} (s:state 64 F) (env:fmap mlstring local_info) :=
forall key i, FLOOKUP env key=Some i -> exists value,FLOOKUP (locals s) key=Some value /\ info_holds i value.
Lemma bind_info {F} (s t:state 64 F) env key v i : matches_locals s env -> info_holds i v ->
matches_locals (set_var key v (set_locals (locals s) t)) (env |+ (key,i)).
Proof.
intros Old I k j;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct (decide _) as [->|diff];[intros [= <-];eauto|apply Old].
Qed.
Lemma typed_bind_cont {F} key sh f args p (s t:state 64 F) out :
evaluate(DecCall key sh f args p,s)=(Some(panSem.Return out),t) ->
exists v (mid last:state 64 F),shape_of v=sh /\ code mid=code s /\
evaluate(p,set_var key v (set_locals (locals s) mid))=(Some(panSem.Return out),last) /\ memory_globals last=memory_globals t.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] mid] eqn:B;[destruct r|];try discriminate.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [Shape _];apply bool_decide_spec in Shape.
destruct (evaluate(p,_)) as [r last] eqn:R;intros [= -> <-];do 3 eexists;split;[exact Shape|split;[exact (evaluate_code_invariant _ _ _ _ B)|split;[exact R|reflexivity]]].
Qed.
Definition fee_reached {F} (rest:prog 64) (s t:state 64 F) out :=
exists (entry last:state 64 F) access vz mem delta,
code entry=code s /\ (access=n2w 100 \/ access=n2w 3000) /\ has_word entry (strlit "access_cost") access /\
has_word entry (strlit "vz") vz /\ FLOOKUP (locals entry) (strlit "x")=Some(panSem.RStruct [ValWord mem;ValWord delta]) /\
evaluate(fee_region rest,entry)=(Some(panSem.Return out),last) /\ memory_globals last=memory_globals t.
Definition reaches_from {F} (env:fmap mlstring local_info) p rest :=
forall (s t:state 64 F) out,matches_locals s env -> evaluate(p,s)=(Some(panSem.Return out),t) -> fee_reached rest s t out.
Lemma reach_transport {F} (s t u z:state 64 F) rest out :
code u=code s -> memory_globals t=memory_globals z -> fee_reached rest u t out -> fee_reached rest s z out.
Proof.
intros C Eq (entry & last & a & vz & m & d & Ce & Facts).
exists entry,last,a,vz,m,d;rewrite <-C,<-Eq;auto.
Qed.
Lemma reach_call {F} env key sh f args q rest : @reaches_from F (env |+ (key,Typed sh)) q rest ->
@reaches_from F env (DecCall key sh f args q) rest.
Proof.
intros IH s t out M Run;destruct (typed_bind_cont _ _ _ _ _ _ _ _ Run) as (v & mid & last & shape & C & Next & Data).
eapply (reach_transport s last _ t rest out);[exact C|exact Data|].
exact (IH _ _ _ (bind_info s mid env key v (Typed sh) M shape) Next).
Qed.
Lemma reach_decl {F} env key sh e q rest i :
(forall (s:state 64 F) v,eval s e=Some v -> shape_of v=sh -> info_holds i v) ->
@reaches_from F (env |+ (key,i)) q rest -> @reaches_from F env (Dec key sh e q) rest.
Proof.
intros info IH s t out M Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s e) as [v|] eqn:V;[|discriminate Run].
destruct (bool_decide _) eqn:Shape;[apply bool_decide_spec in Shape|discriminate Run].
destruct (evaluate(q,_)) as [r u] eqn:Next;injection Run as -> <-.
eapply (reach_transport s u _ _ rest out);[reflexivity|reflexivity|].
exact (IH _ _ _ (bind_info s s env key v i M (info s v V (eq_sym Shape))) Next).
Qed.

Lemma reach_guard {F} env g tag arg q rest : @reaches_from F env q rest ->
@reaches_from F env (Seq (If g (Raise tag arg) panLang.Skip) q) rest.
Proof.
intros IH s t out M Run;destruct (after_raise_guard _ _ _ _ _ _ _ Run) as [_ Tail];exact (IH s t out M Tail).
Qed.
Lemma reach_select {F} env key g a b q rest :
FLOOKUP env key=Some(ExactWord a) -> @reaches_from F (env |+ (key,EitherWord a b)) q rest ->
@reaches_from F env (Seq (If g (Assign Local key (panLang.Const b)) panLang.Skip) q) rest.
Proof.
intros Known IH s t out M Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite (evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run;destruct (eval s g) as [[[v]| | ]|];try discriminate Run.
destruct (bool_decide _) eqn:Z;cbn [negb] in Run.
- rewrite (evaluate_eqn panLang.Skip) in Run;apply (IH s t out);[|exact Run].
intros k j;rewrite FLOOKUP_UPDATE;destruct (decide _) as [->|diff];[|apply M].
intros [= <-];destruct (M _ _ Known) as (x & K & ->);exists (ValWord a);split;auto;left;reflexivity.
- rewrite (evaluate_eqn (Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run;destruct (is_valid_value _ _ _ _);try discriminate Run.
exact (IH _ t out (bind_info s s env key (ValWord b) (EitherWord a b) M (or_intror eq_refl)) Run).
Qed.
Lemma shaped_one (x:v 64) : shape_of x=One -> exists w,x=ValWord w.
Proof. destruct x as [[w]| | ];cbn [shape_of];try discriminate;intros _;exists w;reflexivity. Qed.
Lemma shaped_pair (x:v 64) : shape_of x=Comb [One;One] -> exists a b,x=panSem.RStruct [ValWord a;ValWord b].
Proof.
destruct x as [w|xs|nm fs];try discriminate;destruct xs as [|a [|b [|c rest]]];try discriminate.
cbn [shape_of list.MAP];intros [= A B];destruct (shaped_one _ A) as [u ->],(shaped_one _ B) as [v ->];eauto.
Qed.
Lemma reach_fee {F} env rest :
FLOOKUP env (strlit "access_cost")=Some(EitherWord (n2w 100) (n2w 3000)) ->
FLOOKUP env (strlit "vz")=Some(Typed One) ->
FLOOKUP env (strlit "x")=Some(Typed (Comb [One;One])) ->
@reaches_from F env (fee_region rest) rest.
Proof.
intros A V X s t out M Run;destruct (M _ _ A) as (access & L & RA),(M _ _ V) as (vz & K & SV),(M _ _ X) as (pair & P & SP).
destruct (shaped_one _ SV) as [w ->],(shaped_pair _ SP) as (m & d & ->).
destruct RA as [->| ->];[exists s,t,(n2w 100),w,m,d|exists s,t,(n2w 3000),w,m,d];repeat split;auto.
Qed.
Ltac check_fee_path :=
lazymatch goal with
| |- @reaches_from _ _ (Dec (strlit "transfer_cost") _ _ _) _ =>apply reach_fee;vm_compute;reflexivity
| |- @reaches_from _ _ (Dec _ _ (panLang.Const ?w) _) _=>eapply reach_decl with (i:=ExactWord w);[intros ? ? [= <-] _;reflexivity|check_fee_path]
| |- @reaches_from _ _ (Dec _ ?sh _ _) _=>eapply reach_decl with (i:=Typed sh);[intros ? ? _ H;exact H|check_fee_path]
| |- @reaches_from _ _ (DecCall _ _ _ _ _) _=>apply reach_call;check_fee_path
| |- @reaches_from _ _ (Seq (If _ (Raise _ _) _) _) _=>apply reach_guard;check_fee_path
| |- @reaches_from _ _ (Seq (If _ (Assign _ _ _) _) _) _=>apply reach_select with (a:=n2w 100);[vm_compute;reflexivity|check_fee_path]
end.
End Qzef.

Module Qzf0.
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
Definition ordered_at_frame {F} (s:state 64 F) fp :=
exists hp sp,arena_pointers s hp fp sp /\ ordered_arenas hp fp sp.
Lemma witness_body_frame {F} (s t:state 64 F) hp fp sp root fs mode :
witness_configuration s hp fp sp root fs mode -> evaluate(snd witness_loop,s)=(None,t) -> ordered_at_frame t fp.
Proof.
intros (M & P & O & Top & Md & Ch & Own & Kind) Run.
assert (Cap:scratchEnd<=dimword 64) by (vm_compute;discriminate).
assert (Room:w2n hp<=w2n sp) by (destruct O as (_ & H & L & R & _);lia).
destruct Kind as [(-> & Nonempty)|[(-> & child & Res & Size)| ->]].
- destruct fs as [|f fs];[contradiction|].
destruct (resolve_preserves_branch_owners s t hp fp sp scratchEnd root f fs (w2n sp-w2n fp) M P O Top Md Cap Ch Own Run)
as (next & m & _ & Pt & Ot & _);exists next,sp;auto.
- destruct fs as [|f fs].
+ change (root=n2w 0) in Ch;subst;rewrite (empty_witness_body s Md Top) in Run.
destruct (assignment_state _ _ _ _ Run) as (w & [= <-] & ->);exists hp,sp;auto.
+ destruct f as [|slot].
* destruct (extension_iteration_decreases s t hp fp sp scratchEnd root child fs (w2n sp-w2n fp) M P O Top Res Md ltac:(lia) Cap Ch Run)
as (prev & _ & _ & _ & Pt & Ot & _);exists (heap_next hp (n2w 56)),sp;exact (conj Pt Ot).
* destruct (proj1 Own) as (br & Br & Safe).
destruct (branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs (w2n sp-w2n fp)
M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run) as (top & frames & mode & _ & _ & Pt & _);exists hp,sp;auto.
- destruct (decode_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run) as (next & sp' & top & fs' & m & _ & Pt & Ot & _).
exists next,sp';auto.
Qed.

Fixpoint falls_through (p:prog 64) : bool :=
match p with Dec _ _ _ q | DecCall _ _ _ _ q=>falls_through q
| Seq x y | If _ x y=>falls_through x && falls_through y
| panLang.Call (Some(_,None)) _ _|panLang.Skip=>true
| _=>ordinary_code p end.
Lemma falls_through_sound {F} p : falls_through p=true -> forall (s t:state 64 F) r,
evaluate(p,s)=(r,t) -> ordinary_exit r.
Proof.
induction p;cbn [falls_through];intros H st t r E;try solve [exact (ordinary_code_sound _ H _ _ _ E)|discriminate H].
all: rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct (eval st e);[destruct (bool_decide _)|];try solve [injection E as <- _;exact I].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- _;exact (IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as [A B];destruct (evaluate(p1,st)) as [[o|] u] eqn:L;[injection E as <- <-;exact (IHp1 A _ _ _ L)|exact (IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as [A B];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- _;exact I].
destruct (negb _);[exact (IHp1 A _ _ _ E)|exact (IHp2 B _ _ _ E)].
- destruct o as [[dst [[tag [key h]]|]]|];try discriminate H.
destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
destruct (negb _);[injection E as <- _;exact I|];destruct dst as [[kind key]|];[destruct (is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct (extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct (lookup_code _ _ _) as [[pc [ls rt]]|];[|injection E as <- _;exact I].
destruct (clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] u];[destruct res|];try solve [injection E as <- _;exact I].
destruct (_ && _)%bool;[|injection E as <- _;exact I];destruct (evaluate(p,_)) as [o z] eqn:B;injection E as <- _;exact (IHp H _ _ _ B).
Qed.
Lemma witness_ordinary {F} (s t:state 64 F) r : evaluate(snd witness_loop,s)=(r,t) -> ordinary_exit r.
Proof. apply falls_through_sound;vm_compute;reflexivity. Qed.

Import Qz75.
Lemma witness_scan_frame {F} rank (s:state 64 F) fp :
witness_ranked s rank -> ordered_at_frame s fp -> forall r t,
evaluate(witness_scan,s)=(r,t) -> successful r -> r=None /\ ordered_at_frame t fp.
Proof.
revert s;induction rank as [rank IH] using (well_founded_induction N.lt_wf_0).
intros s ranked frame r t E good.
destruct ranked as [(-> & stop)|(hp & fp' & sp & root & fs & mode & config & ->)].
- rewrite (stopped_witness s stop) in E;injection E as <- <-;auto.
- assert (same:fp'=fp).
{ destruct frame as (h & sp0 & (_ & Fp & _) & _).
destruct config as (_ & (_ & Fp' & _) & _);rewrite Fp in Fp';injection Fp' as ->;reflexivity. }
subst fp'. unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s (fst witness_loop)) as [[[v]| | ]|];try solve [injection E as <- _;contradiction].
destruct (bool_decide _);[injection E as <- <-;auto|].
destruct (clock s=?0);[injection E as <- _;contradiction|].
destruct (evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof (witness_ordinary _ _ _ B) as exit;destruct res;try contradiction;injection E as <- _;contradiction.
+ destruct (witness_body_progress (dec_clock s) u hp fp sp root fs mode config B) as (n & lt & next).
exact (IH n lt u next (witness_body_frame (dec_clock s) u hp fp sp root fs mode config B) r t E good).
Qed.

Definition frame_on_return {F} (s:state 64 F) p fp := forall v t,
evaluate(p,s)=(Some(panSem.Return v),t) -> ordered_at_frame t fp.
Lemma declaration_frame_return {F} p (s:state 64 F) fp :
after_declarations s p (fun u=>frame_on_return u (drop_declarations p) fp) -> frame_on_return s p fp.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact (fun H=>H).
cbn [after_declarations drop_declarations];intros H v t R.
destruct (returned_decl _ _ _ _ _ _ _ R) as (arg & u & V & run & ->).
exact (IH p _ (H _ V) v u run).
Qed.
Theorem witness_decoder_frame {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
frame_on_return s (function_body guestFn__decode_witness_node_body) fp.
Proof.
intros M P O;apply declaration_frame_return.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold frame_on_return.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (start:ordered_at_frame entry fp) by (exists hp,sp;split;assumption).
destruct (evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as eq _;subst res;destruct (witness_scan_frame _ entry fp Rank start _ _ L I) as (bad & _);discriminate bad.
- destruct (witness_scan_frame _ entry fp Rank start _ _ L I) as (_ & done).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context [match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact done.
Qed.
End Qzf0.

Module Qzf1.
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
Definition log_base_expr : exp 64:=Op Add [Const(n2w 375);Panop Mul [Const(n2w 375);Var Local(strlit "ntopics")]].




Lemma add_sat_call_floor {F} (s t:state 64 F) a b pc ls sh v :
code s=guest_table ->lookup_code (code s) (strlit "add_sat") [ValWord a;b]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\ w2n a<=w2n w.
Proof.
intros C L Run.
assert (Fn:FLOOKUP guest_table (strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
eapply sat_lower;[|exact Run];unfold has_word;change (FLOOKUP ((FEMPTY |+ (strlit "a",ValWord a)) |+ (strlit "b",b)) (strlit "a")=Some(ValWord a));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Definition dynamic_log_fee : prog 64 :=
If (Cmp NotEqual (RField 1 (Var Local(strlit "dc"))) (Const(n2w 0)))
(Assign Local(strlit "cost") (Const(n2w 18446744073709551615)))
(Call (Some(Some(Local,strlit "cost"),None)) (strlit "add_sat") [Var Local(strlit "cost");RField 0 (Var Local(strlit "dc"))]).



Definition log_fee_region rest :=
DecCall (strlit "cost") One (strlit "add_sat") [log_base_expr;RField 0 (Var Local(strlit "x"))]
(Seq dynamic_log_fee (Seq (Call (Some(None,None)) (strlit "charge_gas") [Var Local(strlit "cost")]) rest)).
Definition log_post_charge:=match function_body guestFn_op_log with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (Seq _ rest))))))))=>rest
| _=>panLang.Skip end.


Lemma charge_balance_read {F} (s t:state 64 F) ret :
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists ev before,FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) /\
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) /\ gas_cell s ev 64=panSem.Word before.
Proof.
intro E;destruct (returned_decl _ _ _ _ _ _ _ E) as (v & u & Read & _).
change (eval s (gas_load (strlit "ev") 64)=Some v) in Read.
destruct (FLOOKUP (globals s) (strlit "ev")) as [[[ev]| | ]|] eqn:G;try solve [cbn [gas_load gas_addr eval extra.OPT_MMAP] in Read;rewrite G in Read;discriminate Read].
exists ev;pose proof (gas_address_eval s _ ev 64 G) as A.
unfold gas_load in Read;cbn [eval] in Read;rewrite A in Read;cbn [ValWord mem_load mem_load_f is_wf_shape] in Read;destruct (classical_dec _) in Read;try discriminate Read.
destruct (memory s (ev+n2w 64)%w) as [before] eqn:B;exists before;split;[reflexivity|split;[|exact B]].
unfold gas_load;cbn [eval];rewrite A;cbn [ValWord mem_load mem_load_f is_wf_shape];destruct (classical_dec _);[rewrite B;reflexivity|contradiction].
Qed.
End Qzf1.

Module Qzf2.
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

Definition install_continuation :=
match frame_open_tail with DecCall _ _ _ _ (Seq _ stores)=>stores|_=>panLang.Skip end.
Definition frame_link {F} (s:state 64 F) rec parent previous kind msg :=
memory s rec=panSem.Word parent /\ gas_cell s rec 8=panSem.Word previous /\
gas_cell s rec 16=panSem.Word kind /\ gas_cell s rec 40=panSem.Word msg.
Definition record_store offset (e:exp 64) :=
Store (Qz1.increment (strlit "rec") (n2w offset)) e.
Lemma record_write_return {F} offset e tail (s t:state 64 F) ret rec w :
has_word s (strlit "rec") rec -> eval s e=Some(ValWord w) ->
evaluate(Seq (record_store offset e) tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ gas_cell u rec offset=panSem.Word w /\
(forall x,x<>(rec+n2w offset)%w -> memory u x=memory s x) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Rec V E;destruct (return_after_store _ _ _ _ _ _ E) as (u & W & Run).
destruct (stored_word _ _ _ _ _ _ (Qz1.increment_eval s _ _ (n2w offset) Rec) V W) as (_ & Stored & Other).
destruct (store_keeps_bindings _ _ _ _ W) as (L & G);exists u;auto.
Qed.
Lemma set_frame_global {F} name key tail (s t:state 64 F) w ret :
has_word s key w ->
evaluate(Seq (Assign Global name (Var Local key)) tail,s)=(Some(panSem.Return ret),t) ->
evaluate(tail,set_global name (ValWord w) s)=(Some(panSem.Return ret),t).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in E.
cbn [evaluate_body eval] in E;rewrite K in E;destruct (is_valid_value _ _ _ _) in E;[exact E|discriminate E].
Qed.
Theorem install_continuation_return {F} (s t:state 64 F) rec parent previous child kind msg ret :
has_word s (strlit "rec") rec -> has_word s (strlit "parent") parent ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord previous) ->
has_word s (strlit "child") child -> has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(install_continuation,s)=(Some(panSem.Return ret),t) ->
ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ frame_link t rec parent previous kind msg.
Proof.
intros Rec P Prev Child K M E.
destruct (record_write_return 0 (Var Local(strlit "parent")) _ s t ret rec parent Rec P E)
as (u & L0 & G0 & W0 & O0 & E1).
assert (Ru:has_word u (strlit "rec") rec) by (unfold has_word;rewrite L0;exact Rec).
assert (PrevU:eval u (Var Global (strlit "cur_cont"))=Some(ValWord previous)) by
(change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct (record_write_return 8 _ _ u t ret rec previous Ru PrevU E1) as (v & L1 & G1 & W1 & O1 & E2).
assert (Rv:has_word v (strlit "rec") rec) by (unfold has_word;rewrite L1;exact Ru).
assert (Kv:eval v (Var Local(strlit "kind"))=Some(ValWord kind)) by
(unfold has_word in K;cbn [eval];rewrite L1,L0;exact K).
destruct (record_write_return 16 _ _ v t ret rec kind Rv Kv E2) as (z & L2 & G2 & W2 & O2 & E3).
assert (Rz:has_word z (strlit "rec") rec) by (unfold has_word;rewrite L2;exact Rv).
assert (Mz:eval z (Var Local(strlit "msg"))=Some(ValWord msg)) by
(cbn [eval];rewrite L2,L1,L0;exact M).
destruct (record_write_return 40 _ _ z t ret rec msg Rz Mz E3) as (a & L3 & G3 & W3 & O3 & E4).
assert (Ca:has_word a (strlit "child") child) by (unfold has_word;rewrite L3,L2,L1,L0;exact Child).
assert (Ra:has_word a (strlit "rec") rec) by (unfold has_word;rewrite L3;exact Rz).
apply (set_frame_global _ _ _ _ _ _ _ Ca) in E4;apply (set_frame_global _ _ _ (set_global (strlit "ev") (ValWord child) a) _ _ _ Ra) in E4.
rewrite evaluate_eqn in E4;cbn [evaluate_body eval set_global set_globals locals] in E4;rewrite Ca in E4.
destruct (_<=?_) in E4;[injection E4 as <- <-|discriminate E4].
split;[reflexivity|];cbn [empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
change (frame_link a rec parent previous kind msg);unfold frame_link,gas_cell in *.
rewrite <-(proj1 WORD_ADD_0 rec) at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.

Definition continuation_word {F} (s:state 64 F) :=
exists prev,FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord prev).
Lemma continuation_word_preserved {F} p (s t:state 64 F) r :
continuation_word s -> evaluate(p,s)=(r,t) -> continuation_word t.
Proof.
intros (prev & P) E;destruct (evaluate_global_shape_invariant _ _ _ _ _ _ (conj E P)) as ([[w]|fs|name fs] & G & Sh);try discriminate Sh;exists w;exact G.
Qed.
Lemma open_word_binding {F} (s t:state 64 F) key f args tail ret :
continuation_word s ->
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists w (entry last:state 64 F),locals entry=locals s |+ (key,ValWord w) /\
continuation_word entry /\ evaluate(tail,entry)=(Some(panSem.Return ret),last) /\
memory t=memory last /\ globals t=globals last.
Proof.
intros Cont E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];try discriminate E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|];try discriminate E.
destruct (clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] u] eqn:Call;try discriminate E;destruct r;try discriminate E.
destruct (_ && _)%bool eqn:Shapes;try discriminate E;apply Bool.andb_true_iff in Shapes as [OneVal _];apply bool_decide_spec in OneVal.
destruct v as [[w]|fs|name fs];try discriminate OneVal.
destruct (evaluate(tail,_)) as [o last] eqn:Tail;injection E as -> <-.
exists w,(set_var key (ValWord w) (set_locals (locals s) u)),last.
split;[reflexivity|];split;[change (continuation_word u);eapply continuation_word_preserved;[|exact Call];exact Cont|auto].
Qed.
Theorem frame_open_link {F} (s t:state 64 F) parent kind msg ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec previous,ret=ValWord child /\
FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ frame_link t rec parent previous kind msg.
Proof.
intros Ev Cont K M E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & z & Parent & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Parent;rewrite Ev in Parent;injection Parent as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set (start:=st) in * end.
destruct (open_word_binding start z _ _ _ _ _ Cont Body) as (child & u & v & Lu & Cu & Call & Mv & Gv).
destruct (open_word_binding _ _ _ _ _ _ _ Cu Call) as (rec & a & b & La & Ca & Clear & Mb & Gb).
rewrite evaluate_eqn in Clear;cbn [evaluate_body] in Clear;rewrite fix_clock_evaluate in Clear.
lazymatch type of Clear with context [evaluate(?p,a)]=>destruct (evaluate(p,a)) as [[r|] d] eqn:Zero end.
{ injection Clear as -> ->;exfalso;lazymatch type of Zero with evaluate(?p,_)=_=>exact (frame_statement_exit p eq_refl _ _ _ Zero) end. }
destruct (discard_done _ _ _ _ Zero) as (Ld & _).
destruct (continuation_word_preserved _ _ _ _ Ca Zero) as (prev & Current).
assert (D:forall key,FLOOKUP (locals d) key=FLOOKUP (((locals start |+ (strlit "child",ValWord child)) |+ (strlit "rec",ValWord rec))) key)
by (intro key;rewrite Ld,La,Lu;reflexivity).
destruct (install_continuation_return d b rec parent prev child kind msg ret) as (-> & EvB & RecB & Link);
try exact Current;try exact Clear;
try solve [unfold has_word;rewrite D;unfold start;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;first [reflexivity|exact K|exact M]].
exists child,rec,prev;split;[reflexivity|];cbn [set_locals globals];rewrite Gv,Gb.
split;[exact EvB|split;[exact RecB|]];unfold frame_link,gas_cell in *;cbn [set_locals memory];rewrite Mv,Mb;exact Link.
Qed.
End Qzf2.

Module Qzf3.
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
Definition depth_field key:=panLang.Load One (Qz1.increment key (n2w 128)):exp 64.
Lemma child_depth_guard {F} (s:state 64 F) key msg :
has_word s key msg ->
eval s (Cmp Lower (Const(n2w 1024)) (depth_field key))=Some(ValWord(n2w 0)) ->
exists depth,gas_cell s msg 128=panSem.Word depth /\ w2n depth<=1024.
Proof.
intros K G;destruct (cmp_lower_false _ _ _ G) as (c & depth & [= <-] & Read & Bound).
exists depth;split;[exact (read_cell_word _ _ _ _ (Qz1.increment_eval s _ _ _ K) Read)|exact Bound].
Qed.


Definition child_prelude:=match function_body guestFn_start_child with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition frame_open_lookup :
FLOOKUP guest_table (strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One)).
Proof. vm_compute;reflexivity. Qed.
End Qzf3.

Module Qzf4.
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

Lemma copy_slot_other {F} (s t:state 64 F) a p addr :
eval s a=Some(ValWord addr) -> evaluate(Store a (panLang.Load One p),s)=(None,t) ->
forall x,x<>addr -> memory t x=memory s x.
Proof.
intros A E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E.
cbn [eval] in E;destruct (eval s p) as [[[src]|fs|nm fs]|];try discriminate E.
unfold mem_load in E;cbn [mem_load_f] in E;destruct (classical_dec _) in E;try discriminate E.
destruct (is_wf_shape (structs s) One) in E;try discriminate E;cbn [ValWord flatten mem_stores] in E;unfold mem_store in E;destruct (classical_dec _) in E;try discriminate E.
injection E as <-;intros x diff;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
End Qzf4.

Module Qzf5.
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
Lemma after_cleanup_call {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out :
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z, lookup_code (code s) f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v (set_locals (locals s) z))=(Some(panSem.Return out),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (panLang.Call _ _ _)) in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|];[|discriminate E].
destruct (lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[res|] z] eqn:R;[destruct res|];try discriminate E.
- destruct (negb _);[discriminate E|];destruct (is_valid_value _ _ _ _);[|discriminate E].
exists vs,pc,ls,rt,v,z;auto.
- destruct (bool_decide _);[destruct (FLOOKUP _ _)|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
match type of E with context [evaluate(releasing_handler _ _ _ _,?entry)]=>set (handler:=entry) in * end.
destruct (evaluate(releasing_handler _ _ _ _,handler)) as [[r|] u] eqn:H;[injection E as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact I].
Qed.
Lemma return_local_state {F} key (s t:state 64 F) v :
evaluate(panLang.Return (Var Local key),s)=(Some(panSem.Return v),t) -> t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval _ _);[destruct (_<=?_)|];intros H;try discriminate H;injection H as _ <-;reflexivity. Qed.

Lemma mpt_wrapper_frame {F} (s:state 64 F) hp fp sp :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
frame_on_return s (function_body guestFn__decode_witness_node_mpt) fp.
Proof.
intros M P O v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_frame entry hp fp sp M P O _ _ Run) end.
Qed.

Lemma witness_node_restores {F} (s t:state 64 F) hp fp sp v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
exists hp',arena_pointers t hp' fp sp /\ ordered_arenas hp' fp sp.
Proof.
intros M Ptr Ord E.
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
match type of Run with evaluate(_,?entry)=_=>destruct (mpt_wrapper_frame entry hp fp sp M Ptr Ord _ _ Run)
as (hp' & sp' & Pp & Op) end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
exists hp';split.
- change (arena_pointers done0 hp' fp sp);destruct Pp as (H & P & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
- destruct Op as (Base & Limit & _ & _ & _ & Ah & _);destruct Ord as (_ & _ & Low & Order & Hi & _ & Af & As).
destruct Pp as (_ & _);unfold ordered_arenas in *;repeat split;assumption || tauto.
Qed.
End Qzf5.

Module Qzf6.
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
Definition message_program:=match function_body guestFn_child_message with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Fixpoint after_stores (n:nat) (p:prog 64) :=match n,p with S k,Seq (Store _ _) q=>after_stores k q|_,_=>p end.
Definition depth_program:=after_stores 13 message_program.
Definition message_slot off:=Qz1.increment (strlit "m") (n2w off).
Definition static_fields:=match depth_program with Seq _ (Seq _ (Dec _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition protected_field (m addr:word 64) (offsets:list N):=
forall k,List.In k offsets -> addr<>(m+n2w k)%w.

Lemma local_store_frame {F} (s t:state 64 F) m key val off :
has_word s (strlit "m") m -> has_word s key val ->
evaluate(Store (message_slot off) (Var Local key),s)=(None,t) ->
locals t=locals s /\ gas_cell t m off=panSem.Word val /\
forall a,a<>(m+n2w off)%w -> memory t a=memory s a.
Proof.
intros M V E;destruct (store_keeps_bindings _ _ _ _ E) as (Loc & _).
split;[exact Loc|];exact (proj2(stored_word s t (message_slot off) (Var Local key) _ val (increment_eval s _ _ _ M) V E)).
Qed.
Lemma static_fields_frame {F} (s t:state 64 F) m stat disable ret :
has_word s (strlit "m") m -> has_word s (strlit "stat") stat -> has_word s (strlit "disable_pre") disable ->
evaluate(static_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\ forall a,protected_field m a [144;152;160;168] -> memory t a=memory s a.
Proof.
intros M S D E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct (local_store_frame _ _ _ _ _ 144 M S Put) as (Lu & _ & U).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Put1 & Tail1).
assert (Mu:has_word u (strlit "m") m) by (unfold has_word;rewrite Lu;exact M).
pose proof (copy_slot_other _ _ _ _ _ (increment_eval u _ _ (n2w 152) Mu) Put1) as V.
destruct (store_keeps_bindings _ _ _ _ Put1) as (Lv & _).
destruct (return_after_store _ _ _ _ _ _ Tail1) as (w & Put2 & Tail2).
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact Mu).
pose proof (copy_slot_other _ _ _ _ _ (increment_eval v _ _ (n2w 160) Mv) Put2) as W.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Lw & _).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Put3 & End).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Dw:has_word w (strlit "disable_pre") disable) by (unfold has_word;rewrite Lw,Lv,Lu;exact D).
destruct (local_store_frame _ _ _ _ _ 168 Mw Dw Put3) as (Lz & _ & Z).
pose proof (returned_expression _ _ _ _ End) as R;change (FLOOKUP (locals z) (strlit "m")=Some ret) in R;rewrite Lz,Mw in R;injection R as <-.
apply return_local_state in End;subst t;split;[reflexivity|];intros a P.
change (memory z a=memory s a);rewrite Z,W,V,U by (apply P;cbn;auto);reflexivity.
Qed.
Lemma depth_transfer_return {F} (s t:state 64 F) m parent transfer static disable ret :
has_word s (strlit "m") m -> has_word s (strlit "pm") parent ->
has_word s (strlit "transfer") transfer -> has_word s (strlit "is_static") static ->
has_word s (strlit "disable_pre") disable ->
evaluate(depth_program,s)=(Some(panSem.Return ret),t) ->
exists d,gas_cell s parent 128=panSem.Word d /\ ret=ValWord m /\
gas_cell t m 128=panSem.Word(d+n2w 1)%w /\gas_cell t m 136=panSem.Word transfer /\
forall a,protected_field m a [128;136;144;152;160;168] -> memory t a=memory s a.
Proof.
intros M P T S D E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Write & Tail).
destruct (stored_value _ _ _ _ Write) as (val & V).
destruct (addition_inputs _ _ _ _ V) as (d & one & Read & [= <-] & ->).
pose proof (read_cell_word _ _ _ _ (increment_eval s _ _ (n2w 128) P) Read) as Old.
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 128) M) V Write) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Write) as (Lu & _).
assert (Mu:has_word u (strlit "m") m) by (unfold has_word;rewrite Lu;exact M).
assert (Tu:has_word u (strlit "transfer") transfer) by (unfold has_word;rewrite Lu;exact T).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Put & Tail1).
destruct (local_store_frame _ _ _ _ _ 136 Mu Tu Put) as (Lv & Sent & Vfr).
destruct (returned_decl _ _ _ _ _ _ _ Tail1) as (st & last & Init & Body & ->).
change (FLOOKUP (locals v) (strlit "is_static")=Some st) in Init;rewrite Lv,Lu,S in Init;injection Init as <-.
set (entry:=set_var (strlit "stat") (ValWord static) v) in *.
assert (Me:has_word entry (strlit "m") m /\ has_word entry (strlit "stat") static /\ has_word entry (strlit "disable_pre") disable)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv,Lu;repeat split;assumption || reflexivity).
destruct Me as (Me & Se & De).
assert (Result:exists k (z:state 64 F),has_word z (strlit "m") m /\ has_word z (strlit "stat") k /\ has_word z (strlit "disable_pre") disable /\ memory z=memory v /\ evaluate(static_fields,z)=(Some(panSem.Return ret),last)).
{ rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct (eval entry _) as [[[flag]| | ]|] in Body;try discriminate Body;destruct (negb _) in Body.
- rewrite (evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body;destruct (is_valid_value _ _ _ _) in Body;[|discriminate Body].
exists (n2w 1),(set_var (strlit "stat") (ValWord(n2w 1)) entry);repeat split;try exact Body;try reflexivity;
unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Body;exists static,entry;repeat split;assumption || reflexivity. }
destruct Result as (k & z & Mz & Kz & Dz & Mem & B).
destruct (static_fields_frame _ _ _ _ _ _ Mz Kz Dz B) as (Ret & Frame).
exists d;split;[exact Old|split;[exact Ret|]];
split.
- change (memory last (m+n2w 128)%w=panSem.Word(d+n2w 1)%w);rewrite Frame,Mem,Vfr;[exact New|frame_offsets|intros i [<-|[<-|[<-|[<-|[]]]]];frame_offsets].
- split;[|intros a Free].
+ change (memory last (m+n2w 136)%w=panSem.Word transfer);rewrite Frame,Mem;[exact Sent|intros i In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets].
+ change (memory last a=memory s a);rewrite Frame,Mem,Vfr,Other;try reflexivity;try (apply Free;cbn;auto 8).
intros i InTail;apply Free;right;right;exact InTail.
Qed.
Lemma depth_program_return {F} (s t:state 64 F) m parent transfer static disable ret :
has_word s (strlit "m") m -> has_word s (strlit "pm") parent ->
has_word s (strlit "transfer") transfer -> has_word s (strlit "is_static") static ->
has_word s (strlit "disable_pre") disable ->
evaluate(depth_program,s)=(Some(panSem.Return ret),t) ->
exists d,gas_cell s parent 128=panSem.Word d /\ ret=ValWord m /\
gas_cell t m 128=panSem.Word(d+n2w 1)%w /\
forall a,protected_field m a [128;136;144;152;160;168] -> memory t a=memory s a.
Proof.
intros M P T S D E;destruct(depth_transfer_return s t m parent transfer static disable ret M P T S D E)
as (d & Old & Ret & Depth & _ & Rest);exists d;auto.
Qed.
End Qzf6.

Module Qzf7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze0 Qze7 Qzf6 Qzd4 Qz68 Qz1 Qz8c Qz81 Qz51.
Open Scope N_scope.
Definition funding_locals:=map strlit ["mgas";"reservoir"].
Definition starts_message_gas (p:prog 64) :=
match p with Seq (Store (Op Add [Var Local base;Const off]) (Var Local k)) _ =>
bool_decide(base=strlit "m") && (w2n off=?40) && bool_decide(k=strlit "mgas")
| _=>false end.
Definition root_stores tail := Seq (Store (message_slot 40) (loc "mgas"))
(Seq (Store (message_slot 48) (loc "reservoir")) tail).
Definition root_after_stores := match prefix_target starts_message_gas funding_locals launch_tail with
|Some (Seq _ (Seq _ tail))=>tail | _=>Skip end.



Lemma local_address_base {F} (s:state 64 F) key off rhs t :
evaluate(Store (increment key off) rhs,s)=(None,t) ->
exists m,has_word s key m.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body increment eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) key) as [[[m]|vs|tag vs]|] eqn:V;try discriminate.
intros;exists m;exact V.
Qed.

Example launch_to_stores_with_gas:prefix_target starts_message_gas (funding_locals++[strlit "gas"]) launch_tail=Some(root_stores root_after_stores).
Proof. reflexivity. Qed.
Theorem root_funding_with_local_gas {F} root (start s t:state 64 F) reg bank ret :
reached root start launch_tail s -> has_word s (strlit "mgas") reg ->
has_word s (strlit "reservoir") bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) m,reached root start root_after_stores u /\
FLOOKUP(locals u)(strlit "gas")=FLOOKUP(locals s)(strlit "gas") /\
has_word u (strlit "m") m /\ gas_cell u m 40=panSem.Word reg /\
gas_cell u m 48=panSem.Word bank /\ evaluate(root_after_stores,u)=(Some(panSem.Return ret),last).
Proof.
intros R Reg Bank E;destruct (checked_prefix _ _ _ _ launch_to_stores_with_gas _ _ _ _ _ R E)
as (v & last & Reach & Slots & Run).
destruct (return_after_store _ _ _ _ _ _ Run) as (x & First & More).
destruct (return_after_store _ _ _ _ _ _ More) as (u & Second & End).
destruct (local_address_base _ _ _ _ _ First) as (m & M).
assert (G:has_word v (strlit "mgas") reg) by (unfold has_word;rewrite (Slots _ (or_introl eq_refl));exact Reg).
assert (B:has_word v (strlit "reservoir") bank) by (unfold has_word;rewrite (Slots _ (or_intror (or_introl eq_refl)));exact Bank).
destruct (local_store_frame _ _ _ _ _ _ M G First) as (L & Gas & _).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite L;exact M).
assert (Bx:has_word x (strlit "reservoir") bank) by (unfold has_word;rewrite L;exact B).
destruct (local_store_frame _ _ _ _ _ _ Mx Bx Second) as (L' & Reservoir & Other).
assert (D:(m+n2w 40)%w<>(m+n2w 48)%w) by (intro Eq;apply (proj1(offset_equal m 40 48 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate).
exists u,last,m;split.
- eapply reached_child;[eapply reached_child;[exact Reach|exact (seq_right_run _ _ _ _ First)]|exact (seq_right_run _ _ _ _ Second)].
- split;[rewrite L',L;exact(Slots _ (or_intror(or_intror(or_introl eq_refl))))|].
split;[unfold has_word;rewrite L';exact Mx|];split;[unfold gas_cell;rewrite Other by exact D;exact Gas|auto].
Qed.
Theorem root_funding_written {F} root (start s t:state 64 F) reg bank ret :
reached root start launch_tail s -> has_word s (strlit "mgas") reg ->
has_word s (strlit "reservoir") bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) m,reached root start root_after_stores u /\
has_word u (strlit "m") m /\ gas_cell u m 40=panSem.Word reg /\
gas_cell u m 48=panSem.Word bank /\ evaluate(root_after_stores,u)=(Some(panSem.Return ret),last).
Proof.
intros R G B E;destruct(root_funding_with_local_gas _ _ _ _ _ _ _ R G B E)
as (u & last & m & Site & _ & Ptr & Reg & Bank & End_).
exists u,last,m;auto.
Qed.

Import Qz67 Qze6 Qz5 Qz3.
Definition process_message_binding (p:prog 64) :=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "process_message_call") | _=>false end.
Definition message_continuation := match find_binding (strlit "out") root_after_stores with
|Some(DecCall _ _ _ _ tail)=>tail | _=>Skip end.
Definition invoke_message := DecCall (strlit "out") One (strlit "process_message_call")
[loc "m"] message_continuation.
Example constructed_message_call :
prefix_target process_message_binding [strlit "m"] root_after_stores=Some invoke_message.
Proof. reflexivity. Qed.
Lemma reached_code {F} root (s:state 64 F) p t : reached root s p t -> code t=code s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
first [eapply evaluate_code_invariant;eassumption|
match goal with E:evaluate(_,?st)=(_,?z) |- _=>exact (evaluate_code_invariant _ _ _ _ E) end].
Qed.
Theorem funded_message_invocation {F} (s t:state 64 F) reg bank ret :
code s=guest_table -> has_word s (strlit "mgas") reg -> has_word s (strlit "reservoir") bank ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists (funded caller entry done_:state 64 F) m out,
reached launch_tail s root_after_stores funded /\
gas_cell funded m 40=panSem.Word reg /\ gas_cell funded m 48=panSem.Word bank /\
reached root_after_stores funded invoke_message caller /\
has_word caller (strlit "m") m /\ has_word entry (strlit "msg") m /\
memory entry=memory caller /\
evaluate(function_body guestFn_process_message_call,entry)=(Some(panSem.Return out),done_).
Proof.
Local Opaque launch_tail root_after_stores invoke_message guest_table.
intros C G B Run.
destruct (root_funding_written _ _ _ _ _ _ _ (reached_root _ s) G B Run)
as (funded & last & m & R & M & Gas & Bank & More).
destruct (checked_prefix _ _ _ _ constructed_message_call _ _ _ _ _ (reached_root _ funded) More)
as (caller & last' & Reach & Slots & Bind).
assert (Mc:has_word caller (strlit "m") m) by (unfold has_word;rewrite (Slots _ (or_introl eq_refl));exact M).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & out & z & rest & Args & L & Call & _).
cbn [extra.OPT_MMAP loc eval] in Args;rewrite Mc in Args;injection Args as <-.
rewrite (reached_code _ _ _ _ Reach),(reached_code _ _ _ _ R),C in L.
assert (Fn:FLOOKUP guest_table (strlit "process_message_call")=Some([(strlit "msg",One)],(function_body guestFn_process_message_call,One)))
by (vm_compute;reflexivity).
Local Opaque guestFn_process_message_call function_body evaluate.
unfold lookup_code in L. rewrite Fn in L. destruct (_ && _)%bool in L;[|discriminate L]. injection L as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>exists funded,caller,st,z,m,out end.
split;[exact R|];split;[exact Gas|];split;[exact Bank|];split;[exact Reach|];split;[exact Mc|].
split;[reflexivity|split;[reflexivity|exact Call]].
Qed.
End Qzf7.

Module Qzf8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz3 Qz1 Qz8c Qz50 Qz51 Qz5c Qz4d Qz68 Qzd4.
Open Scope N_scope.
Local Opaque evaluate.
Theorem charge_spent_counter {F} (s t:state 64 F) ev before amount ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) -> has_word s (strlit "amount") amount ->
eval s (gas_load (strlit "ev") 64)=Some(ValWord before) ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists prior,gas_cell s ev 184=panSem.Word prior /\ gas_cell t ev 184=panSem.Word(prior+amount)%w /\ globals t=globals s.
Proof.
intros Ev Amt Gas E;unfold function_body in E;cbn [guestFn_charge_gas body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (gl & u & Loaded & Body & ->).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Loaded;rewrite Gas in Loaded;injection Loaded as <-.
set (entry:=set_var (strlit "gl") (ValWord before) s) in *.
destruct (after_raise_guard _ _ _ _ _ _ _ Body) as (_ & Stores).
assert (G:has_word entry (strlit "gl") before /\ has_word entry (strlit "amount") amount).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as [Bal Cost].
destruct (return_after_store _ _ _ _ _ _ Stores) as (x & Debit & Next).
assert (Diff:eval entry (Op Sub [Var Local (strlit "gl");Var Local (strlit "amount")])=Some(ValWord(before-amount)%w))
by (cbn [eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof (gas_address_eval entry _ ev 64 Ev) as Slot.
destruct (stored_word _ _ _ _ _ _ Slot Diff Debit) as (_ & _ & FirstOther).
destruct (store_keeps_bindings _ _ _ _ Debit) as (Loc & Globals).
destruct (return_after_store _ _ _ _ _ _ Next) as (y & Charge & Run).
destruct (stored_value _ _ _ _ Charge) as (val & Sum).
destruct (addition_inputs _ _ _ _ Sum) as (left & right & ReadOld & Amount & ->).
assert (EvX:FLOOKUP (globals x) (strlit "ev")=Some(ValWord ev)) by (rewrite Globals;exact Ev).
destruct (stored_word _ _ _ _ _ _ (gas_address_eval x _ ev 184 EvX) Sum Charge) as (_ & New & _).
assert (ReadAmount:has_word x (strlit "amount") right) by exact Amount.
unfold has_word in ReadAmount;rewrite Loc,Cost in ReadAmount;injection ReadAmount as <-.
pose proof (read_cell_word _ _ _ _ (gas_address_eval x _ ev 184 EvX) ReadOld) as Old.
pose proof (proj2(store_keeps_bindings _ _ _ _ Charge)) as Gy.
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct (_<=?_);[injection Run as <- <-|discriminate Run].
exists left;split;[|split].
- unfold gas_cell;rewrite <-Old,FirstOther;[reflexivity|].
intro Eq;apply (proj1 (offset_equal ev 184 64 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate.
- exact New.
- change (globals y=globals s);rewrite Gy,Globals;reflexivity.
Qed.
End Qzf8.

Module Qzf9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qze9 Qz8c Qz82 Qz55 Qz54 Qze0 Qze7 Qze6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition zero_value_expr : exp 64:=panLang.RStruct (repeat (Const(n2w 0)) 4).
Definition reserve_args:list(exp 64):=[zero_value_expr;loc "gw";gas_load(strlit "ev") 64;Const(n2w 0);Const(n2w 0)].
Definition charge_reserved:=Call (Some(None,None)) (strlit "charge_gas") [RField 0 (loc "mcg")].
Definition reserve_site tail:=DecCall (strlit "mcg") (Comb [One;One]) (strlit "calculate_message_call_gas")
reserve_args (Seq charge_reserved tail).
Definition request_site tail:=DecCall (strlit "gw") One (strlit "sat_word") [loc "gasv"] (reserve_site tail).
Definition request_mark (p:prog 64):=match p with DecCall k _ _ _ _=>bool_decide(k=strlit "gw")|_=>false end.
Definition reserve_tail (p:prog 64):=match find_binding (strlit "mcg") p with Some(DecCall _ _ _ _ (Seq _ tail))=>tail|_=>Skip end.
Definition reserve_path f:=let p:=function_body f in prefix_target request_mark [] p=Some(request_site(reserve_tail p)).
Example checked_reserve_paths : reserve_path guestFn_op_staticcall /\ reserve_path guestFn_op_delegatecall.
Proof. split;reflexivity. Qed.

Definition reserve_locals request left:=FEMPTY |++ List.combine
(map strlit ["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[zero_value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma reserve_lookup request left :
lookup_code guest_table (strlit "calculate_message_call_gas")
[zero_value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =
Some(function_body guestFn_calculate_message_call_gas,(reserve_locals request left,Comb[One;One])).
Proof.
unfold lookup_code;assert(D:FLOOKUP guest_table (strlit "calculate_message_call_gas")=
Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(function_body guestFn_calculate_message_call_gas,Comb[One;One]))) by (vm_compute;reflexivity).
rewrite D;match goal with |- context [bool_decide ?P]=>assert (B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.

Example reserve_pure : arithmetic_body (arithmetic_function 2) (function_body guestFn_calculate_message_call_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reserve_amount {F} (s t:state 64 F) request left out :
code s=guest_table -> evaluate(function_body guestFn_calculate_message_call_gas,
set_locals (reserve_locals request left) s)=(Some(panSem.Return out),t) ->
exists child,out=panSem.RStruct[ValWord child;ValWord child] /\
w2n child=N.min (w2n request) (w2n left-w2n left/64) /\ memory_globals t=memory_globals s.
Proof.
intros C E;set (st:=set_locals (reserve_locals request left) s) in *.
destruct(calculate_message_gas_stipend st t left request out C eq_refl eq_refl eq_refl eq_refl E) as
(stipend & _ & Zero & child & -> & Clamp).
rewrite (Zero eq_refl),(proj1 WORD_ADD_0).
exists child;split;[reflexivity|split;[exact Clamp|]].
exact(arithmetic_body_sound _ (@arithmetic_functions_sound F 2) _ reserve_pure st t _ C E).
Qed.
End Qzf9.

Module Qzfa.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qz55 Qzea Qze8 Qze9 Qza1 Qzed.
Import Qzee.



Definition value_premium value : N:=if bool_decide(value=zero_value) then 0 else 9000.
End Qzfa.

Module Qzfb.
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
Import Qzd0 Qz8f.
Local Opaque evaluate.
Import Qz55 Qzea Qze8 Qze9 Qza1 Qzed.
Import Qzee Qz47.
Import Qzef Qzfa.
Lemma regular_slot_defined {F} (s t:state 64 F) rv :
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
exists ev before,FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) /\
memory s (ev+n2w 64)%w=panSem.Word before /\ eval s (gas_load (strlit "ev") 64)=Some(ValWord before).
Proof.
intro Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (gl & u & Read & _).
change (eval s (gas_load (strlit "ev") 64)=Some gl) in Read.
destruct (FLOOKUP (globals s) (strlit "ev")) as [[[ev]|fs|tag fs]|] eqn:E;
try solve [unfold gas_load,gas_addr in Read;cbn [eval extra.OPT_MMAP] in Read;rewrite E in Read;discriminate Read].
exists ev;destruct (memory s (ev+n2w 64)%w) as [before] eqn:B;exists before;split;[reflexivity|split;[reflexivity|]].
unfold gas_load in *;cbn [eval] in *;rewrite (gas_address_eval s _ ev 64 E) in *;cbn [ValWord] in *.
destruct (is_wf_shape _ _) in *;try discriminate Read;unfold mem_load in *;cbn [mem_load_f] in *.
destruct (classical_dec _) in *;try discriminate Read;rewrite B;reflexivity.
Qed.





Import Qz2c Qzec.
End Qzfb.

Module Qzfc.
Import Base Classical.
Import panLang.
Import panSem.
Import Qze0 Qz81 Qzc Qz10 Qz11.
Open Scope N_scope.

Fixpoint before_mark (mark:prog 64->bool) (p:prog 64):prog 64:=
if mark p then Skip else match p with
| Dec k sh e b=>Dec k sh e (before_mark mark b)
| Seq a b=>Seq a (before_mark mark b)
| DecCall k sh f args b=>DecCall k sh f args (before_mark mark b)
| _=>p end.

Lemma before_target mark p:mark p=true -> before_mark mark p=Skip.
Proof. destruct p;intro H;cbn [before_mark];rewrite H;reflexivity. Qed.
Local Opaque evaluate source_work.
(** Cutting at a reached statement replaces its entire dynamic cost with
    the cost of Skip. Calls and completed commands in the prefix keep their
    actual evaluation states and grades. *)
Theorem prefix_work_split {F} mark target (u:state 64 F) p s :
caller_path mark target u p s ->
forall total suffix, source_work statement_steps p s=Some total ->
source_work statement_steps target u=Some suffix ->
exists t prefix,evaluate(before_mark mark p,s)=(None,t) /\
source_work statement_steps (before_mark mark p) s=Some prefix /\ total+1=prefix+suffix.
Proof.
intro Path;induction Path as [On|k sh e b s v Off V Sh P IH|a b s mid Off A P IH|
k sh f args q s pc ls rt v mid Off Entry Call Sh Rt P IH];intros total suffix W S.
- rewrite (before_target _ _ On);exists u,1;split;[rewrite evaluate_eqn;reflexivity|].
split;[rewrite source_work_unfold;reflexivity|rewrite W in S;injection S as <-;lia].
- cbn [before_mark];rewrite Off.
assert (Test:bool_decide(sh=shape_of v)=true) by (apply bool_decide_spec;exact Sh).
destruct(source_work_total statement_steps b (set_var k v s)) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite V,Test,<-source_work_unfold in W.
change (prefix_grade (statement_steps(Dec k sh e b)) (source_work statement_steps b (set_var k v s))=Some total) in W.
rewrite J in W;injection W as <-.
eexists _,(statement_steps(Dec k sh e b)+h);split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite V,Test;unfold set_var in Run;rewrite Run;reflexivity.
+ split;[rewrite source_work_unfold;cbn [work_layer];rewrite V,Test,<-source_work_unfold;
change (prefix_grade (statement_steps(Dec k sh e b)) (source_work statement_steps (before_mark mark b) (set_var k v s))=Some(statement_steps(Dec k sh e b)+h));rewrite H;reflexivity|lia].
- cbn [before_mark];rewrite Off.
destruct(source_work_total statement_steps a s) as (i & I).
destruct(source_work_total statement_steps b mid) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
exists t,(1+(i+h));split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact Run.
+ rewrite source_work_unfold in W|-*;cbn [work_layer] in W|-*;rewrite A,<-!source_work_unfold,I in W|-*.
rewrite J in W;rewrite H;injection W as <-;change (Some (1+(i+h))=Some (1+(i+h)) /\ 1+(i+j)+1=1+(i+h)+suffix);split;[reflexivity|lia].
- cbn [before_mark];rewrite Off.
destruct Entry as (vs & Args & Look & Clock);apply N.eqb_neq in Clock.
assert (Shapes:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true) by (apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
set (entry:=set_locals ls (dec_clock s)) in *;set (cont:=set_var k v (set_locals(locals s) mid)) in *.
destruct(source_work_total statement_steps pc entry) as (i & I).
destruct(source_work_total statement_steps q cont) as (j & J).
destruct(IH j suffix J S) as (t & h & Run & H & Eq).
set (local:=statement_steps(DecCall k sh f args q)).
eexists _,(local+(i+h));split.
+ rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look,Clock,fix_clock_evaluate;fold entry;rewrite Call,Shapes;fold cont;rewrite Run;reflexivity.
+ rewrite source_work_unfold in W|-*;cbn [work_layer] in W|-*;unfold call_work in W|-*;
rewrite Args,Look,Clock in W|-*;fold entry in W|-*;rewrite Call,Shapes,I in W|-*;fold cont in W|-*;rewrite J in W;rewrite H;injection W as <-.
change (Some(local+(i+h))=Some(local+(i+h)) /\ local+(i+j)+1=local+(i+h)+suffix);split;[reflexivity|lia].
Qed.
End Qzfc.

Module Qzfd.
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
Definition copy_address k:exp 64:=Op Add ([Var Local(strlit "dst");Var Local(strlit "i")]++
if k=?0 then [] else [Const(n2w k)]).
Lemma copy_address_eval {F} (s:state 64 F) dst x k :
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) ->
eval s (copy_address k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold copy_address;destruct (N.eqb_spec k 0) as [->|Nz];cbn [eval extra.OPT_MMAP app];rewrite D,X.
- change (Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite (proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Definition copy_store byte k src:prog 64:=if byte:bool then StoreByte (copy_address k) src else Store (copy_address k) (panLang.Load One src).
Inductive copy_block (d:N):prog 64->Prop:=
| copy_advance:copy_block d (Assign Local (strlit "i") (increment (strlit "i") (n2w d)))
| copy_write byte k src tail:k<d -> copy_block d tail -> copy_block d (Seq(copy_store byte k src) tail).
Lemma copy_block_writes {F} d p:copy_block d p -> forall (s t:state 64 F) dst x size,
has_word s (strlit "dst") dst -> has_word s (strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct (assignment_state _ _ _ _ E) as (? & _ & ->);intros a R;reflexivity.
- destruct (seq_done _ _ _ _ E) as (u & Put & Tail).
pose proof (copy_address_eval s dst x k D X) as A.
assert (Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size) by (rewrite frame_slot_offset by lia;lia).
assert (Post:locals u=locals s /\ unchanged_around_bytes s u (w2n dst) size).
{ destruct byte;cbn [copy_store] in Put.
- destruct (byte_write_range _ _ _ _ _ _ _ A Inside Put) as (L & _ & O);auto.
- split;[exact(proj1(store_keeps_bindings _ _ _ _ Put))|intros a R].
apply (copy_slot_other _ _ _ _ _ A Put);intros ->;lia. }
destruct Post as (L & O);assert (Du:has_word u (strlit "dst") dst) by (unfold has_word;rewrite L;exact D).
assert (Xu:has_word u (strlit "i") (n2w x)) by (unfold has_word;rewrite L;exact X).
intros a Range;rewrite (IHcopy_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_copy_block:=first [apply copy_advance|
lazymatch goal with |-copy_block _ (Seq (StoreByte (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (copy_write _ true k)
| |-copy_block _ (Seq (StoreByte _ _) _)=>apply (copy_write _ true 0)
| |-copy_block _ (Seq (Store (Op _ [_;_;Const(n2w ?k)]) _) _)=>apply (copy_write _ false k)
| |-copy_block _ (Seq (Store _ _) _)=>apply (copy_write _ false 0) end;[lia|check_copy_block]].
Definition copy_cursor {F} (s:state 64 F) dst size:=exists x,x<=size /\ cursor s (strlit "i") (strlit "n") x size /\ has_word s (strlit "dst") dst.
Definition copy_segment {F} dst size (p:prog 64):=forall s t:state 64 F,copy_cursor s dst size ->
evaluate(p,s)=(None,t) -> copy_cursor t dst size /\ unchanged_around_bytes s t (w2n dst) size.
Lemma copy_loop_segment {F} dst size full d p :
copy_block d p -> store_body p=true -> counter_effect (strlit "i") p=Some d ->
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
destruct Cur as [I Narg];pose proof (copy_block_writes d p Shape (dec_clock s) u dst x size D I Go Cap B) as Mem.
pose proof (counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
pose proof (counter_effect_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B in D';cbn [effect_post] in D';rewrite (proj1 WORD_ADD_0) in D'.
pose proof (counter_effect_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B in N';cbn [effect_post] in N';rewrite (proj1 WORD_ADD_0) in N'.
destruct (IH (size-(x+d)) ltac:(lia) (x+d) eq_refl u t Go (conj I' N') D' E) as (C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Definition cannot_return {F} p:=forall (s t:state 64 F) v,evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma copy_loop_no_return {F} g p:store_body p=true -> @cannot_return F (While g p).
Proof.
intros Shape s t value;remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _);[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
- pose proof (stores_finish p (dec_clock s) Shape) as R;rewrite B in R;destruct r;contradiction || discriminate E.
- pose proof (evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact (IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Definition copy_prefix {F} dst size p:=@cannot_return F p /\ @copy_segment F dst size p.
Lemma copy_prefix_seq {F} dst size p q:@copy_prefix F dst size p -> @copy_prefix F dst size q ->
@copy_prefix F dst size (Seq p q).
Proof.
intros (Np & P) (Nq & Q);split.
- intros s t v E;destruct (seq_return_after _ _ _ _ _ Np E) as (u & _ & R);exact(Nq _ _ _ R).
- intros s t C E;destruct (seq_done _ _ _ _ E) as (u & A & B).
destruct (P _ _ C A) as (Cu & O);destruct (Q _ _ Cu B) as (Ct & O');split;[exact Ct|intros a R;rewrite O',O by exact R;reflexivity].
Qed.
Lemma copy_prefix_if {F} dst size e p:@copy_prefix F dst size p -> @copy_prefix F dst size (If e p panLang.Skip).
Proof.
intros (N & P);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact(N _ _ _ E)|rewrite evaluate_eqn in E;discriminate E].
- intros s t C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [[[w]| | ]|];try discriminate E;destruct (negb _);[exact(P _ _ C E)|rewrite evaluate_eqn in E;injection E as <-;split;[exact C|intros a R;reflexivity]].
Qed.
Lemma copy_prefix_tail {F} dst size p q:@copy_prefix F dst size p ->
(forall (s t:state 64 F) v,copy_cursor s dst size -> evaluate(q,s)=(Some(panSem.Return v),t) -> unchanged_around_bytes s t (w2n dst) size) ->
forall (s t:state 64 F) v,copy_cursor s dst size -> evaluate(Seq p q,s)=(Some(panSem.Return v),t) -> unchanged_around_bytes s t (w2n dst) size.
Proof.
intros (N & P) Q s t v C E;destruct (seq_return_after _ _ _ _ _ N E) as (u & A & B).
destruct (P _ _ C A) as (Cu & O);intros a R;rewrite (Q _ _ _ Cu B a R);exact(O a R).
Qed.
Lemma copied_range {F} (s t:state 64 F) dst size ret :
has_word s (strlit "dst") dst -> has_word s (strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n dst) size.
Proof.
intros D Len Fit Room E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Run & ->).
set (start:=set_var (strlit "i") (ValWord(n2w 0)) s) in Run.
assert (C:copy_cursor start dst size) by (exists 0;split;[lia|];unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (unchanged_around_bytes start last (w2n dst) size).
eapply (copy_prefix_tail dst size);[| |exact C|exact Run].
2:{ apply copy_prefix_tail;[|apply copy_prefix_tail;[|intros st en v _ R;rewrite (return_zero_state _ _ _ R);intros a H;reflexivity]].
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (copy_loop_segment dst size true 8)|apply (copy_loop_segment dst size false 1)];
[check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply copy_prefix_if,copy_prefix_seq.
all:split;[apply copy_loop_no_return;reflexivity|].
all:first [apply (copy_loop_segment dst size true 32)|apply (copy_loop_segment dst size true 8)];
[check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End Qzfd.

Module Qzfe.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import ast.
Import panLang.
Import Ast.
Import Qz3.
Open Scope N_scope.
Definition base32:N:=2^32.
Definition bn_digits:list N:=[3632069959;1008765974;1752287885;2541841041;2172737629;3092268470;3778125865;811880050].
Definition bn_prime :N:=List.fold_right (fun x r=>x+base32*r) 0 bn_digits.
Definition correction_factor:N:=3834012553.


Definition reg (name:string):exp 64:=Var Local(strlit name).
Definition literal n:exp 64:=panLang.Const(n2w n).
Definition low32 x:=Op And [x;literal (base32-1)].
Definition high32 x:=panLang.Shift Lsr x (literal 32).
Definition product32 x y:=Panop Mul [x;y]:exp 64.
Definition assign (name:string) e:=Assign Local(strlit name) e:prog 64.
Definition input_a:=["a0";"a1";"a2";"a3";"a4";"a5";"a6";"a7"].
Definition input_b:=["b0";"b1";"b2";"b3";"b4";"b5";"b6";"b7"].
Definition factors:=["m0";"m1";"m2";"m3";"m4";"m5";"m6";"m7"].
Definition outputs:=["u0";"u1";"u2";"u3";"u4";"u5";"u6"].
Definition digit_name (xs:list string) i:=List.nth i xs "".
Definition add_product x y: list(prog 64):=
[assign "pr" (product32 x y);assign "L" (Op Add [reg "L";low32(reg "pr")]);
assign "H" (Op Add [reg "H";high32(reg "pr")])].
Definition diagonal (col:nat) (eligible:nat->nat->bool) (term:nat->nat->list(prog 64)):=
List.flat_map (fun i=>let j:=(col-i)%nat in if (Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then term i j else []) (List.seq 0 8).
Definition products_at col:=diagonal col (fun _ _=>true)
(fun i j=>add_product (reg(digit_name input_a i)) (reg(digit_name input_b j))).
Definition corrections_at col:=diagonal col (fun _ j=>negb(Nat.eqb j 0))
(fun i j=>add_product (reg(digit_name factors i)) (literal(List.nth j bn_digits 0))).
Definition finish_low col:=let m:=digit_name factors col in
[assign "dg" (low32(reg "col"));assign m (low32(product32 (reg "dg") (literal correction_factor)));
assign "pr" (product32 (reg m) (literal 3632069959));assign "col2" (Op Add [reg "dg";low32(reg "pr")]);
assign "c" (Op Add [high32(reg "col");reg "H";high32(reg "col2");high32(reg "pr")])].
Definition finish_high col:=
[assign (digit_name outputs (col-8)%nat) (low32(reg "col"));assign "c" (Op Add [high32(reg "col");reg "H"])].
Definition column_code col:=products_at col ++ corrections_at col ++ [assign "col" (Op Add [reg "L";reg "c"])] ++
(if Nat.ltb col 8 then finish_low col else finish_high col) ++ [assign "L" (literal 0);assign "H" (literal 0)].
Fixpoint assignment_tail (p:prog 64):prog 64:=match p with Seq (Assign Local _ _) tail=>assignment_tail tail|_=>p end.
Fixpoint after_inputs (p:prog 64):prog 64:=match p with Dec _ _ _ tail=>after_inputs tail|_=>p end.
Definition accumulator:=after_inputs(function_body guestFn_fq_mul).
Definition output_reduction:=assignment_tail accumulator.
Theorem guest_montgomery_columns :
accumulator=List.fold_right (@Seq 64) output_reduction (List.flat_map column_code (List.seq 0 15)).
Proof. vm_compute;reflexivity. Qed.
End Qzfe.

Module Qzff.
Import Base.
Import Qzfe.
Import panLang.
Open Scope N_scope.
Definition low_digit x:=x mod base32.
Definition high_digit x:=x/base32.
Definition cancelling_digit x:=low_digit (low_digit x*correction_factor).
Definition correction_product x:=cancelling_digit x*3632069959.
Lemma split_digit x : x=low_digit x+base32*high_digit x.
Proof. unfold low_digit,high_digit;pose proof (N.div_mod x base32 ltac:(discriminate));lia. Qed.
Lemma low_digit_bound x : low_digit x<base32.
Proof. apply N.mod_lt;discriminate. Qed.
Lemma correction_cancels x : low_digit(low_digit x+low_digit(correction_product x))=0.
Proof.
unfold low_digit,correction_product,cancelling_digit,low_digit.
set (d:=x mod base32).
rewrite (N.Div0.mul_mod_idemp_l (d*correction_factor) 3632069959 base32).
rewrite N.Div0.add_mod_idemp_r.
replace (d+d*correction_factor*3632069959) with (d*(1+3632069959*correction_factor)) by ring.
rewrite (N.Div0.mul_mod d (1+3632069959*correction_factor) base32).
change ((1+3632069959*correction_factor) mod base32) with 0;rewrite N.mul_0_r;reflexivity.
Qed.
Definition carry_low l h carry:=
let col:=l+carry in let pr:=correction_product col in
high_digit col+h+high_digit(low_digit col+low_digit pr)+high_digit pr.
Definition carry_high l h carry:=high_digit(l+carry)+h.
Lemma low_column_balance l h carry :
l+base32*h+carry+correction_product(l+carry)=base32*carry_low l h carry.
Proof.
set (col:=l+carry);pose proof (split_digit col);pose proof (split_digit (correction_product col));
pose proof (split_digit (low_digit col+low_digit(correction_product col))) as S.
rewrite correction_cancels in S;unfold carry_low;fold col;unfold base32 in *;lia.
Qed.
Lemma high_column_balance l h carry :
l+base32*h+carry=low_digit(l+carry)+base32*carry_high l h carry.
Proof. pose proof(split_digit(l+carry));unfold carry_high,base32 in *;lia. Qed.
Fixpoint column_parts (products:list N):N*N:=
match products with []=>(0,0)|p::ps=>let '(l,h):=column_parts ps in (low_digit p+l,high_digit p+h) end.
Lemma column_parts_balance ps : let '(l,h):=column_parts ps in
List.fold_right N.add 0 ps=l+base32*h.
Proof.
induction ps as [|p ps IH];[reflexivity|];cbn [column_parts List.fold_right];destruct (column_parts ps) as [l h].
pose proof(split_digit p);unfold base32 in *;lia.
Qed.
Lemma column_parts_bounds ps : List.Forall (fun x=>x<base32*base32) ps ->
let '(l,h):=column_parts ps in let n:=N.of_nat(List.length ps) in l<=n*(base32-1) /\ h<=n*(base32-1).
Proof.
intro H;induction H as [|p ps P _ IH];[split;reflexivity|];cbn [column_parts List.length];destruct (column_parts ps) as [l h].
rewrite Nat2N.inj_succ;destruct IH;pose proof(low_digit_bound p).
assert (high_digit p<base32) by (apply N.div_lt_upper_bound;[discriminate|exact P]).
unfold base32 in *;lia.
Qed.
(** There are at most eight input products and seven old correction products. *)
Lemma carry_register_bounds l h carry :
l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
let col:=l+carry in let pr:=correction_product col in
col<base32*base32 /\ pr<base32*base32 /\ low_digit col+low_digit pr<base32*base32 /\
carry_low l h carry<32*base32 /\ carry_high l h carry<32*base32.
Proof.
intros L H C col pr.
assert (P:pr<base32*base32).
{ unfold pr,correction_product,cancelling_digit;pose proof(low_digit_bound (low_digit col*correction_factor));unfold base32 in *;lia. }
pose proof(low_digit_bound col) as D;pose proof(low_digit_bound pr) as R.
assert (Col:col<47*base32) by (unfold col,base32 in *;lia).
assert (Ch:high_digit col<47) by (apply N.div_lt_upper_bound;[discriminate|rewrite N.mul_comm;exact Col]).
assert (Ph:high_digit pr<base32) by (apply N.div_lt_upper_bound;[discriminate|exact P]).
assert (Dh:high_digit (low_digit col+low_digit pr)<2) by (apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]).
unfold carry_low,carry_high;fold col pr;unfold base32 in *;repeat split;lia.
Qed.
End Qzff.
