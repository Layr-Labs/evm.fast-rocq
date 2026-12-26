From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Stdlib Require Lia Arith.Wf_nat.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.HOL.src.string Require string.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.semantics Require targetProps.
From Galette.cakeml.semantics.proofs Require semanticsProps.

Module Qz0.
(** Reflect a clock budget from a Pancake body. None requests a stronger
    summary, e.g. a loop invariant or a callee specification. *)
Import Base.
Import panLang.
Import panSem.
Import Lia Arith.Wf_nat.
Open Scope N_scope.

Fixpoint source_cost {a} (p : prog a) : option N :=
match p with
| panLang.Skip | Assign _ _ _ | panLang.Return _ | Annot _ _ => Some 0
| Store _ _ | Store32 _ _ | StoreByte _ _ | Primitive _ _ _ | panLang.Break | panLang.Continue | Raise _ _ => Some 0
| ExtCall _ _ _ _ _ | ShMemLoad _ _ _ _ | ShMemStore _ _ _ => Some 0
| Dec _ _ _ p => source_cost p
| Tick => Some 1
| Seq p q =>
match source_cost p, source_cost q with
| Some m, Some n => Some (m+n) | _, _ => None end
| If _ p q =>
match source_cost p, source_cost q with
| Some m, Some n => Some (N.max m n) | _, _ => None end
| _ => None
end.

Ltac split_matches :=
repeat match goal with
| |- context [match ?v with _ => _ end] => destruct v eqn:?
end.

(** An actual execution from any clock has at most this much clock loss,
    including executions that exit early or exhaust the supplied clock. *)
Theorem source_cost_sound {a F} (p : prog a) n :
source_cost p = Some n -> forall s : state a F,
clock s <= n + clock (snd (evaluate (p,s))).
Proof.
revert n. induction p; intros n H start_state; cbn [source_cost] in H; try discriminate;
try (injection H as E; subst n).
all: rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
all: try match goal with
| A : forall n, source_cost ?p = Some n -> _,
B : forall n, source_cost ?q = Some n -> _ |- _ =>
destruct (source_cost p) as [m|] eqn:E; try discriminate;
destruct (source_cost q) as [k|] eqn:G; try discriminate;
injection H as H; subst n
end.
all: try match goal with
| A : forall n, Some ?m = Some n -> _,
B : forall n, Some ?k = Some n -> _ |- _ =>
specialize (A m eq_refl start_state);
repeat match goal with
| |- context [match evaluate (?p, ?t) with _ => _ end] =>
destruct (evaluate (p,t)) as [r mid] eqn:Er; simpl in A; destruct r
end;
try specialize (B k eq_refl mid);
try specialize (B k eq_refl start_state)
end.
all: try match goal with
| IH : forall n, source_cost ?p = Some n -> _,
E : source_cost ?p = Some ?n |- _ =>
specialize (IH n E);
repeat match goal with
| |- context [match evaluate (?p, ?t) with _ => _ end] =>
specialize (IH t); destruct (evaluate (p,t)) eqn:?; cbn [snd] in IH
| |- context [match ?x with _ => _ end] => destruct x eqn:?
end;
cbn [snd clock set_locals] in *; lia
end.
all: cbn [sh_mem_load sh_mem_store]; split_matches;
cbn [snd clock dec_clock set_clock empty_locals set_locals set_ffi] in *;
try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
cbn [clock set_kvar set_var set_global set_locals set_globals set_memory upd_locals]; try lia.
all: unfold sh_mem_load, sh_mem_store; split_matches;
cbn [snd clock empty_locals set_locals set_ffi];
try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
cbn [clock set_kvar set_var set_global set_locals set_globals upd_locals]; lia.
Qed.

Import Ast.





(** A postcondition sees both the control result and the remaining state.
    The budget measures clock consumed on this particular invocation. *)






(** Each true-guard iteration costs one tick plus its body budget. A body
    which continues must re-establish the invariant at a smaller rank. *)



(** Tail calls and ordinary calls with no exception handler take one tick
    plus the callee budget. Saving a return value preserves the clock. *)
Theorem call_argument_cost {a F} caltyp fname args b (s : state a F)
(no_handler : match caltyp with Some (_,Some _) => False | _ => True end)
(callee_bound : forall vs p ls sh,
extra.OPT_MMAP (eval s) args = Some vs ->
lookup_code (code s) fname vs = Some (p,(ls,sh)) ->
let entry := set_locals ls (dec_clock s) in
clock entry <= b + clock (snd (evaluate (p,entry)))) :
clock s <= 1 + b + clock (snd (evaluate
(Call caltyp fname args,s))).
Proof.
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) args) as [vs|] eqn:A; [|cbn [snd]; lia].
destruct (lookup_code (code s) fname vs) as [[p [ls sh]]|] eqn:L;
[|cbn [snd]; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; lia|].
apply N.eqb_neq in C. rewrite fix_clock_evaluate.
specialize (callee_bound vs p ls sh eq_refl L).
destruct (evaluate (p,set_locals ls (dec_clock s))) as [r t] eqn:E.
cbn zeta in callee_bound. rewrite ?E in callee_bound.
cbn [snd set_locals dec_clock set_clock clock] in callee_bound.
destruct caltyp as [[dest [handler|]]|]; try contradiction;
destruct r as [r|]; try destruct r; split_matches;
cbn [snd empty_locals set_locals clock];
try match goal with |- context [set_kvar ?vk _ _ _] => destruct vk end;
cbn [set_kvar set_var set_global upd_locals set_locals set_globals clock]; lia.
Qed.

Theorem call_without_handler_cost {a F} caltyp fname args b (s : state a F)
(no_handler : match caltyp with Some (_,Some _) => False | _ => True end)
(callee_bound : forall vs p ls sh,
lookup_code (code s) fname vs = Some (p,(ls,sh)) ->
let entry := set_locals ls (dec_clock s) in
clock entry <= b + clock (snd (evaluate (p,entry)))) :
clock s <= 1 + b + clock (snd (evaluate
(Call caltyp fname args,s))).
Proof.
apply call_argument_cost; [exact no_handler|]. intros vs p ls sh _; apply callee_bound.
Qed.

Import panProps.
Import finite_map.

(** Price the catch branch in the caller's local environment after the
    exceptional callee has consumed its own ticks. *)
Theorem handled_call_cost {a F} dest tag slot handler fname args m n (s : state a F)
(callee_bound : forall vs p ls sh,
lookup_code (code s) fname vs = Some (p,(ls,sh)) ->
let entry := set_locals ls (dec_clock s) in clock entry <= m + clock (snd (evaluate (p,entry))))
(handler_bound : forall t : state a F, code t = code s ->
clock t <= n + clock (snd (evaluate (handler,t)))) :
clock s <= 1+m+n + clock (snd (evaluate (Call (Some (dest,Some (tag,(slot,handler)))) fname args,s))).
Proof.
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) args) as [vs|]; [|cbn [snd]; lia].
destruct (lookup_code (code s) fname vs) as [[p [ls sh]]|] eqn:L; [|cbn [snd]; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate. specialize (callee_bound _ _ _ _ L). cbv zeta in callee_bound.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [[r|] t] eqn:E;
cbn [clock snd set_locals dec_clock set_clock] in callee_bound.
all: try (cbn [snd]; lia).
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct.
destruct r; try (cbn [clock snd empty_locals set_locals]; lia).
- destruct (negb _); [cbn [snd]; lia|]. destruct dest as [[kind key]|]; [|cbn [clock snd set_locals]; lia].
destruct (is_valid_value _ _ _ _); [destruct kind|]; cbn [snd clock set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
- destruct (bool_decide _); [|cbn [snd clock empty_locals set_locals]; lia].
destruct (FLOOKUP _ _) as [shape|]; [|cbn [snd]; lia].
destruct (_ && _)%bool; [|cbn [snd]; lia].
match goal with |- context [evaluate (handler,?u)] =>
specialize (handler_bound u Ct); destruct (evaluate (handler,u)) end.
cbn [snd clock set_var upd_locals set_locals] in *; lia.
Qed.
End Qz0.

Module Qz1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Definition increment (i : mlstring) (step : word 64) :=
Op asm.Add [Var Local i; Const step].

Definition added_to i (e : exp 64) :=
match e with
| Op asm.Add [Var Local j; Const step] => if decide (i=j) then Some (w2n step) else None
| _ => None end.

Lemma added_to_shape i e d :
added_to i e = Some d -> e = increment i (n2w d).
Proof.
destruct e; try discriminate. destruct b; try discriminate.
destruct l as [|first rest]; [discriminate|].
destruct first; try discriminate. destruct v; try discriminate.
destruct rest as [|second rest]; [discriminate|]. destruct second; try discriminate.
destruct rest; [|discriminate]. cbn [added_to]. destruct (decide _) as [->|]; [|discriminate].
intros [= <-]; unfold increment; rewrite n2w_w2n; reflexivity.
Qed.

(** Success records the net addition to a local on every fall-through.
    Early returns and errors terminate the loop before the next guard. *)
Fixpoint counter_effect i (p : prog 64) : option N :=
match p with
| panLang.Skip | Store _ _ | StoreByte _ _ | Store32 _ _ | Annot _ _
| ShMemStore _ _ _ | Tick | panLang.Return _ | Raise _ _ | panLang.Break => Some 0
| Assign Local j e => if decide (i=j) then added_to i e else Some 0
| Assign Global _ _ | ShMemLoad _ Global _ _ => Some 0
| ShMemLoad _ Local j _ => if decide (i=j) then None else Some 0
| Dec j _ _ q => if decide (i=j) then None else counter_effect i q
| Call (Some (None,None)) _ _ => Some 0
| DecCall j _ _ _ q => if decide (i=j) then None else counter_effect i q
| Seq p q => match counter_effect i p,counter_effect i q with
| Some n, Some m => Some (n+m) | _,_ => None end
| If _ p q => match counter_effect i p,counter_effect i q with
| Some n,Some m => if n =? m then Some n else None | _,_ => None end
| _ => None end.

Definition has_word {F} (s : state 64 F) i (w : word 64) :=
FLOOKUP (locals s) i = Some (ValWord w).

Lemma increment_eval {F} (s : state 64 F) i w step :
has_word s i w -> eval s (increment i step) = Some (ValWord (w+step)%w).
Proof.
intro H. unfold increment. cbn [eval extra.OPT_MMAP]. rewrite H.
change (Some (ValWord (w + (step + n2w 0))%w) = Some (ValWord (w+step)%w)).
rewrite (proj1 WORD_ADD_0); reflexivity.
Qed.

Definition effect_post {F} i (w : word 64) (r : option (panSem.result 64)) (s : state 64 F) : Prop :=
match r with None => has_word s i w | Some panSem.Continue => False | _ => True end.

Lemma counter_effect_sound {F} i p d :
counter_effect i p = Some d ->
forall (s : state 64 F) w, has_word s i w ->
let (r,t) := evaluate (p,s) in effect_post i (w+n2w d)%w r t.
Proof.
revert d; induction p; intros d checked st0 initialWord H; cbn [counter_effect] in checked; try discriminate.
all: try match type of checked with Some 0 = Some _ => injection checked as <-; rewrite (proj1 WORD_ADD_0) end.
all: rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
all: try match type of checked with context [match ?vk with Local => _ | Global => _ end] =>
destruct vk; cbn [counter_effect] in checked end.
all: try match type of checked with context [if decide (?idx = ?j) then added_to _ _ else _] =>
destruct (decide (idx=j)) as [<-|different];
[apply added_to_shape in checked; subst; rewrite (increment_eval _ _ _ _ H);
destruct (is_valid_value _ _ _ _); [unfold effect_post,has_word; cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE; destruct (decide (idx=idx)); congruence|exact Logic.I]
|injection checked as <-; rewrite (proj1 WORD_ADD_0);
destruct (eval _ _) as [val|]; [destruct (is_valid_value _ _ _ _)|]; try exact Logic.I;
unfold effect_post,has_word; cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE; destruct (decide _); congruence] end.
all: try match type of checked with Some 0 = Some _ => injection checked as <-; rewrite (proj1 WORD_ADD_0) end.
all: try solve [repeat first [exact H | exact Logic.I | progress cbn [effect_post] |
match goal with
| |- context [eval ?s ?e] => destruct (eval s e)
| |- context [FLOOKUP ?m ?k] => destruct (FLOOKUP m k)
| |- context [if ?b then _ else _] => destruct b
| |- context [mem_stores ?a ?v ?d ?m] => destruct (mem_stores a v d m)
| |- context [panSem.mem_store_32 ?m ?d ?b ?a ?w] => destruct (panSem.mem_store_32 m d b a w)
| |- context [panSem.mem_store_byte ?m ?d ?b ?a ?w] => destruct (panSem.mem_store_byte m d b a w)
| v : panSem.v _ |- _ => destruct v
| v : panSem.word_lab _ |- _ => destruct v
end]].
- destruct (decide (i=m)) as [|different]; [discriminate|].
destruct (eval st0 e) as [v|]; [|exact Logic.I].
destruct (bool_decide _); [|exact Logic.I].
set (entry := set_locals _ st0).
assert (at_entry : has_word entry i initialWord).
{ unfold has_word,entry. cbn [set_locals locals]. rewrite FLOOKUP_UPDATE.
destruct (decide _); congruence. }
specialize (IHp _ checked entry _ at_entry).
destruct (evaluate (p,entry)) as [[r|] t]; [destruct r; exact IHp|].
unfold effect_post,has_word in *. cbn [set_locals locals].
unfold res_var. destruct (FLOOKUP (locals st0) m);
rewrite ?FLOOKUP_UPDATE, ?DOMSUB_FLOOKUP_THM; destruct (decide _); congruence.
- destruct (counter_effect i p1) as [x|] eqn:E1; [|discriminate].
destruct (counter_effect i p2) as [y|] eqn:E2; [|discriminate].
injection checked as <-. pose proof (IHp1 x eq_refl st0 initialWord H) as first.
destruct (evaluate (p1,st0)) as [[r|] mid].
+ destruct r; cbn [effect_post] in *; tauto.
+ specialize (IHp2 y eq_refl mid _ first). rewrite <- word_add_n2w,WORD_ADD_ASSOC; exact IHp2.
- destruct (counter_effect i p1) as [x|] eqn:E1; [|discriminate].
destruct (counter_effect i p2) as [y|] eqn:E2; [|discriminate].
destruct (N.eqb_spec x y) as [<-|]; [|discriminate].
injection checked as <-. specialize (IHp1 x eq_refl st0 initialWord H). specialize (IHp2 x eq_refl st0 initialWord H).
destruct (eval _ _) as [[[v]|fields|name fields]|]; try exact Logic.I.
destruct (bool_decide _); assumption.
- destruct o as [[[dest|] [handler|]]|]; try discriminate checked.
injection checked as <-. rewrite (proj1 WORD_ADD_0).
destruct (extra.OPT_MMAP _ _) as [vs|]; [|exact Logic.I].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|exact Logic.I].
destruct (clock st0 =? 0); [exact Logic.I|]. rewrite fix_clock_evaluate.
destruct (evaluate (q,_)) as [[r|] u]; [|exact Logic.I].
destruct r; try exact Logic.I. destruct (negb _); [exact Logic.I|exact H].
- destruct (decide (i=m)) as [|different]; [discriminate checked|].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|exact Logic.I].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|exact Logic.I].
destruct (clock st0 =? 0); [exact Logic.I|]. rewrite fix_clock_evaluate.
destruct (evaluate (q,_)) as [[r|] u]; [|exact Logic.I].
destruct r; try exact Logic.I. destruct (_ && _)%bool; [|exact Logic.I].
set (entry := set_var _ _ _).
assert (at_entry : has_word entry i initialWord).
{ unfold entry,has_word. cbn [set_var set_locals locals]. rewrite FLOOKUP_UPDATE.
destruct (decide _); congruence. }
specialize (IHp _ checked entry _ at_entry).
destruct (evaluate (p,entry)) as [[r|] t]; [destruct r; exact IHp|].
unfold effect_post,has_word in *. cbn [set_locals locals].
unfold res_var. destruct (FLOOKUP (locals st0) m);
rewrite ?FLOOKUP_UPDATE, ?DOMSUB_FLOOKUP_THM; destruct (decide _); congruence.
- destruct (decide (i=m)) as [|different]; [discriminate checked|].
injection checked as <-. rewrite (proj1 WORD_ADD_0).
destruct (eval st0 e) as [[[addr]|fs|nm fs]|]; try exact Logic.I.
destruct (lookup_kvar _ _ _) as [[[localWord]|fields|nm fields]|]; try exact Logic.I.
unfold sh_mem_load. repeat match goal with |- context [if ?b then _ else _] => destruct b end; try exact Logic.I.
all: destruct (ffi.call_FFI _ _ _ _) as [host bytes|out]; [|exact Logic.I].
all: unfold effect_post,has_word; cbn [locals set_ffi set_kvar set_var set_locals];
rewrite FLOOKUP_UPDATE; destruct (decide _); congruence.
- destruct (eval st0 e) as [[[addr]|fs|nm fs]|]; try exact Logic.I.
destruct (lookup_kvar _ _ _) as [[[localWord]|fields|nm fields]|]; try exact Logic.I.
unfold sh_mem_load. repeat match goal with |- context [if ?b then _ else _] => destruct b end; try exact Logic.I.
all: destruct (ffi.call_FFI _ _ _ _); [exact H|exact Logic.I].
- destruct (eval st0 e) as [[[addr]|fs|nm fs]|]; try exact Logic.I.
destruct (eval st0 e0) as [[[bytes]|fs|nm fs]|]; try exact Logic.I.
unfold sh_mem_store. repeat match goal with |- context [if ?b then _ else _] => destruct b end;
try exact Logic.I.
all: destruct (ffi.call_FFI _ _ _ _); [exact H|exact Logic.I].
Qed.
End Qz1.

Module Qz2.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Definition current_index {F} (s : state 64 F) i :=
match FLOOKUP (locals s) i with Some (Val (Word w)) => w2n w | _ => 0 end.
Definition visits limit stride index := (limit+(stride-1)-index)/stride.

Lemma visits_successor limit stride index :
0 < stride -> index < limit ->
visits limit stride index = 1+visits limit stride (index+stride).
Proof.
intros. unfold visits. replace (limit+(stride-1)-index) with
((limit+(stride-1)-(index+stride))+1*stride) by lia.
rewrite N.div_add by lia. lia.
Qed.

Lemma index_of_word {F} (s : state 64 F) i w :
has_word s i w -> current_index s i = w2n w.
Proof. unfold has_word,current_index; intros ->; reflexivity. Qed.

Lemma lower_true {F} (s : state 64 F) i rhs w :
eval s (Cmp Lower (Var Local i) rhs) = Some (ValWord w) -> w <> n2w 0 ->
exists index upper, has_word s i index /\ eval s rhs = Some (ValWord upper) /\ w2n index < w2n upper.
Proof.
cbn [eval]. destruct (FLOOKUP (locals s) i) as [[[index]|fields|name fields]|] eqn:I; try discriminate.
destruct (eval s rhs) as [[[upper]|fields|name fields]|] eqn:U; try discriminate.
cbn [word_cmp]. rewrite word_lo_w2n. destruct (w2n index <? w2n upper) eqn:L; intros E nz; injection E as E.
- exists index,upper. split; [exact I|]. split; [reflexivity|now apply N.ltb_lt].
- congruence.
Qed.

Definition ordered_index {F} (project : word 64 -> N) (s : state 64 F) i :=
match FLOOKUP (locals s) i with Some (Val (Word w)) => project w | _ => 0 end.
Lemma ordered_index_word {F} project (s : state 64 F) i w :
has_word s i w -> ordered_index project s i = project w.
Proof. unfold ordered_index,has_word; intros ->; reflexivity. Qed.

Theorem ordered_counter_cost {F} (project : word 64 -> N) i guard body stride limit body_ticks (inv : state 64 F -> Prop)
(delta : counter_effect i body = Some stride)
(positive : 0 < stride) (successor : forall w, project w < limit -> project (w+n2w stride)%w = project w+stride)
(admissible : N -> Prop)
(advance : forall index, index < limit -> admissible (index+stride))
(taken : forall s w, inv s -> admissible (ordered_index project s i) ->
eval s guard = Some (ValWord w) -> w <> n2w 0 ->
exists idx, has_word s i idx /\ project idx < limit)
(keep : forall s t, inv s -> evaluate (body,dec_clock s) = (None,t) -> inv t)
(price : forall s : state 64 F, inv s ->
clock (dec_clock s) <= body_ticks + clock (snd (evaluate (body, dec_clock s)))):
forall s, inv s -> admissible (ordered_index project s i) ->
clock s <= (1+body_ticks)*visits limit stride (ordered_index project s i) +
clock (snd (evaluate (While guard body,s))).
Proof.
intros s. remember (visits limit stride (ordered_index project s i)) as rank eqn:R. revert s R.
induction rank as [rank IH] using (well_founded_induction N.lt_wf_0).
intros s R I valid. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
destruct (eval s guard) as [[[g]|fs|nm fs]|] eqn:G; try (cbn [snd]; lia).
destruct (bool_decide (g = n2w 0)) eqn:Z; cbn [negb]; [cbn [snd]; lia|].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
assert (NZ : g <> n2w 0) by (intro E; apply (proj2 (bool_decide_spec _)) in E; congruence).
destruct (taken _ _ I valid G NZ) as [idx [V L]].
rewrite (ordered_index_word project _ _ _ V),visits_successor in R by assumption.
pose proof (price s I) as B. pose proof (counter_effect_sound i body stride delta (dec_clock s) idx V) as step.
destruct (evaluate (body,dec_clock s)) as [res t] eqn:run.
cbn [clock dec_clock set_clock snd] in B.
destruct res as [r|]; [destruct r; cbn [effect_post snd] in *; try contradiction; nia|].
cbn [effect_post] in step. pose proof (ordered_index_word project _ _ _ step) as next.
rewrite successor in next by exact L.
specialize (IH (visits limit stride (ordered_index project t i)) ltac:(rewrite next; lia) t eq_refl (keep _ _ I run) ltac:(rewrite next; now apply advance)).
rewrite next in IH. nia.
Qed.

Theorem guarded_counter_cost {F} i guard body stride limit body_ticks (inv : state 64 F -> Prop)
(delta : counter_effect i body = Some stride)
(positive : 0 < stride) (safe : limit+(stride-1) < dimword 64)
(admissible : N -> Prop)
(advance : forall index, index < limit -> admissible (index+stride))
(taken : forall s w, inv s -> admissible (current_index s i) ->
eval s guard = Some (ValWord w) -> w <> n2w 0 ->
exists idx, has_word s i idx /\ w2n idx < limit)
(keep : forall s t, inv s -> evaluate (body,dec_clock s) = (None,t) -> inv t)
(price : forall s : state 64 F, inv s ->
clock (dec_clock s) <= body_ticks + clock (snd (evaluate (body, dec_clock s)))):
forall s, inv s -> admissible (current_index s i) ->
clock s <= (1+body_ticks)*visits limit stride (current_index s i) +
clock (snd (evaluate (While guard body,s))).
Proof.
eapply (ordered_counter_cost w2n); try eassumption.
intros w lt. unfold word_add. rewrite !w2n_n2w.
rewrite (N.mod_small stride (dimword 64)) by lia. rewrite N.mod_small by lia; reflexivity.
Qed.

Theorem counter_loop_cost {F} i rhs body stride limit body_ticks (inv : state 64 F -> Prop)
(delta : counter_effect i body = Some stride)
(positive : 0 < stride) (safe : limit+(stride-1) < dimword 64)
(upper : forall s w, inv s -> eval s rhs = Some (ValWord w) -> w2n w <= limit)
(keep : forall s t, inv s -> evaluate (body,dec_clock s) = (None,t) -> inv t)
(price : forall s : state 64 F, inv s ->
clock (dec_clock s) <= body_ticks + clock (snd (evaluate (body, dec_clock s)))):
forall s, inv s ->
clock s <= (1+body_ticks)*visits limit stride (current_index s i) +
clock (snd (evaluate (While (Cmp Lower (Var Local i) rhs) body,s))).
Proof.
intros s I. eapply guarded_counter_cost with (inv:=inv) (admissible:=fun _ => True);
try eassumption; try exact Logic.I.
- intros; exact Logic.I.
- intros st w H _ G nz. destruct (lower_true st i rhs w G nz) as [idx [up [V [U L]]]].
exists idx; split; [exact V|specialize (upper _ _ H U); lia].
Qed.

(** A preserved length parameter supplies an input-sensitive guard bound. *)
Theorem local_length_loop {F} i nvar body stride bound ticks
(delta : counter_effect i body = Some stride)
(frame : counter_effect nvar body = Some 0)
(cost : source_cost body = Some ticks) (positive : 0 < stride)
(safe : w2n bound+(stride-1) < dimword 64) :
forall s : state 64 F, has_word s nvar bound ->
clock s <= (1+ticks)*visits (w2n bound) stride (current_index s i) +
clock (snd (evaluate (While (Cmp Lower (Var Local i) (Var Local nvar)) body,s))).
Proof.
eapply counter_loop_cost with (inv:=fun s => has_word s nvar bound); try eassumption.
- intros st w V. cbn [eval]; rewrite V. intros [= <-]; lia.
- intros st t V E. pose proof (counter_effect_sound nvar body 0 frame (dec_clock st) bound V) as B.
rewrite E,(proj1 WORD_ADD_0) in B. exact B.
- intros; exact (source_cost_sound _ _ cost _).
Qed.

Definition counted_scan i nvar body ret : prog 64 :=
Dec i One (Const (n2w 0))
(Seq (While (Cmp Lower (Var Local i) (Var Local nvar)) body) (panLang.Return ret)).

Theorem scan_clock {F} i nvar body ret stride bound ticks
(distinct : nvar <> i) (delta : counter_effect i body = Some stride)
(frame : counter_effect nvar body = Some 0) (cost : source_cost body = Some ticks)
(positive : 0 < stride) (safe : w2n bound+(stride-1) < dimword 64) :
forall s : state 64 F, has_word s nvar bound ->
clock s <= (1+ticks)*visits (w2n bound) stride 0 +
clock (snd (evaluate (counted_scan i nvar body ret,s))).
Proof.
intros s V. unfold counted_scan. rewrite evaluate_eqn. cbn [evaluate_body eval].
destruct (bool_decide _) eqn:valid; [|cbn [snd]; lia].
set (entry := set_locals _ s).
assert (I : has_word entry i (n2w 0)).
{ unfold entry,has_word; cbn [set_locals locals]. rewrite FLOOKUP_UPDATE.
destruct (decide _); congruence. }
assert (Nw : has_word entry nvar bound).
{ unfold entry,has_word; cbn [set_locals locals]. rewrite FLOOKUP_UPDATE.
destruct (decide _); congruence. }
pose proof (local_length_loop _ _ _ _ _ _ delta frame cost positive safe entry Nw) as W.
rewrite (index_of_word _ _ _ I) in W. change (w2n (n2w 0 : word 64)) with 0 in W.
change (clock entry) with (clock s) in W.
rewrite (evaluate_eqn (Seq _ _)),fix_clock_evaluate || rewrite (evaluate_eqn (Seq _ _)).
cbn [evaluate_body]. rewrite fix_clock_evaluate.
destruct (evaluate (While _ _,entry)) as [[r|] t]; cbn [snd clock set_locals] in *; [lia|].
pose proof (source_cost_sound (panLang.Return ret) 0 eq_refl t) as T.
destruct (evaluate (panLang.Return ret,t)); cbn [snd clock set_locals] in *; lia.
Qed.

Import string.
Import Ast.
Definition scan_body (d : decl 64) :=
match d with Function f => match body f with Dec _ _ _ (Seq (While _ b) _) => b | _ => panLang.Skip end
| _ => panLang.Skip end.

Lemma unit_scan_cost {F} body ret (s : state 64 F) n :
counter_effect (strlit "i") body = Some 1 ->
counter_effect (strlit "n") body = Some 0 -> source_cost body = Some 0 ->
has_word s (strlit "n") n -> clock s <= w2n n +
clock (snd (evaluate (counted_scan (strlit "i") (strlit "n") body ret,s))).
Proof.
intros D K T V. pose proof (scan_clock (strlit "i") (strlit "n") body ret 1 n 0
ltac:(discriminate) D K T ltac:(lia) ltac:(pose proof (w2n_lt n); lia) s V) as B.
unfold visits in B. rewrite N.div_1_r in B.
eapply N.le_trans; [exact B|]. apply N.add_le_mono_r. lia.
Qed.
Theorem is_zero_bytes_cost {F} (s : state 64 F) n :
has_word s (strlit "n") n -> clock s <= w2n n +
clock (snd (evaluate (match guestFn_is_zero_bytes with Function f => body f | _ => panLang.Skip end,s))).
Proof.
exact (unit_scan_cost (scan_body guestFn_is_zero_bytes) (Const (n2w 1)) s n eq_refl eq_refl eq_refl).
Qed.

Theorem output_write_cost {F} (s : state 64 F) n :
has_word s (strlit "n") n -> clock s <= w2n n +
clock (snd (evaluate (match guestFn_output_write with Function f => body f | _ => panLang.Skip end,s))).
Proof.
exact (unit_scan_cost (scan_body guestFn_output_write) (Const (n2w 0)) s n eq_refl eq_refl eq_refl).
Qed.

(** Bias the modular word by 2^63. The resulting unsigned order is exactly
    the signed order, including counters that start below zero. *)
Definition signed_index (w : word 64) := (w2n w + INT_MIN 64) mod dimword 64.

Lemma signed_index_Z w : Z.of_N (signed_index w) = (Zs w + Z.of_N (INT_MIN 64))%Z.
Proof.
unfold Zs,signed_index. pose proof (w2n_lt w).
pose proof (@dimword_IS_TWICE_INT_MIN 64) as twice.
destruct (N.leb_spec (INT_MIN 64) (w2n w)).
- replace (w2n w+INT_MIN 64) with ((w2n w-INT_MIN 64)+1*dimword 64) by lia.
rewrite N.Div0.mod_add, N.mod_small by lia. lia.
- rewrite N.mod_small by lia. lia.
Qed.

Lemma signed_index_step w stride limit :
signed_index w < limit -> limit+(stride-1) < dimword 64 ->
signed_index (w+n2w stride)%w = signed_index w + stride.
Proof.
intros lt safe. unfold signed_index,word_add. rewrite !w2n_n2w.
rewrite (N.mod_small stride (dimword 64)) by lia.
rewrite N.Div0.add_mod_idemp_l.
replace (w2n w+stride+INT_MIN 64) with ((w2n w+INT_MIN 64)+stride) by lia.
rewrite <- N.Div0.add_mod_idemp_l. fold (signed_index w).
apply N.mod_small; lia.
Qed.

Definition signed_limit (rhs : exp 64) :=
match rhs with Const w => signed_index w | _ => dimword 64-1 end.
Lemma signed_guard_taken {F} (s : state 64 F) i rhs w :
eval s (Cmp Less (Var Local i) rhs) = Some (ValWord w) -> w <> n2w 0 ->
exists idx, has_word s i idx /\ signed_index idx < signed_limit rhs.
Proof.
cbn [eval]. destruct (FLOOKUP (locals s) i) as [[[idx]|fs|nm fs]|] eqn:I; try discriminate.
destruct (eval s rhs) as [[[up]|fs|nm fs]|] eqn:U; try discriminate. cbn [word_cmp]. rewrite word_lt_Zs.
destruct (Z.ltb_spec (Zs idx) (Zs up)); intros [= <-] nz; [|congruence].
exists idx. split; [exact I|].
assert (lt : signed_index idx < signed_index up).
{ pose proof (signed_index_Z idx). pose proof (signed_index_Z up). lia. }
assert (ub : signed_index up < dimword 64) by (apply N.mod_lt; discriminate).
destruct rhs; cbn [signed_limit]; try lia.
cbn [eval] in U; injection U as ->. exact lt.
Qed.
End Qz2.

Module Qz3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.

(** The same induction handles a full-block guard and the byte tail. *)
Definition chunk_guard i n d (full : bool) : exp 64 :=
if full then Cmp NotLower (Var Local n) (increment i (n2w d))
else Cmp Lower (Var Local i) (Var Local n).

Definition cursor {F} (s : state 64 F) i n index length :=
has_word s i (n2w index) /\ has_word s n (n2w length).

Lemma chunk_guard_eval {F} (s : state 64 F) i n d full x size :
cursor s i n x size -> x <= size -> size+d < dimword 64 ->
(full = false -> d = 1) ->
eval s (chunk_guard i n d full) =
Some (ValWord (if x+d <=? size then n2w 1 else n2w 0)).
Proof.
intros [I L] le fit unit. destruct full; unfold chunk_guard; cbn [eval].
- rewrite L,(increment_eval s i _ _ I). cbn [ValWord word_cmp].
unfold word_hs. change (let '(_,_,c,_) := _ in c) with
(negb (word_lo (n2w size : word 64) (n2w x+n2w d)%w)).
rewrite word_lo_w2n,word_add_n2w,!w2n_n2w,!N.mod_small by lia.
destruct (N.ltb_spec size (x+d)),(N.leb_spec (x+d) size); try lia; reflexivity.
- rewrite I,L. cbn [ValWord word_cmp]. rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
specialize (unit eq_refl). destruct (N.ltb_spec x size),(N.leb_spec (x+d) size); try lia; reflexivity.
Qed.

Fixpoint store_body (p : prog 64) :=
match p with Store _ _ | Store32 _ _ | StoreByte _ _ | Assign _ _ _ | panLang.Skip => true
| Seq p q => store_body p && store_body q | _ => false end.

Lemma store_body_break {F} body (s : state 64 F) t : store_body body = true ->
evaluate (body,s) <> (Some panSem.Break,t).
Proof.
revert s t. induction body; intros st0 final C; try discriminate C;
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
all: try solve [repeat match goal with |- context [match ?e with _ => _ end] => destruct e end; discriminate].
apply Bool.andb_true_iff in C as [P Q].
destruct (evaluate (body1,st0)) as [[r|] mid] eqn:E; [intro eq; injection eq as -> ->; exact (IHbody1 _ _ P E)|apply IHbody2; exact Q].
Qed.

Definition chunk_count x size d := (size-x)/d.
Definition chunk_end x size d := x+d*chunk_count x size d.

Theorem chunk_scan_until_exit {F} i n body d full size
(pos : 0 < d) (fit : size+d < dimword 64) (unit : full = false -> d=1)
(delta : counter_effect i body = Some d) (frame : counter_effect n body = Some 0)
(zero : source_cost body = Some 0) (no_break : forall (s t:state 64 F),evaluate(body,s)<>(Some panSem.Break,t)) :
forall x (s : state 64 F), x <= size -> cursor s i n x size ->
let (r,t) := evaluate (While (chunk_guard i n d full) body,s) in
clock s <= chunk_count x size d + clock t /\
(r = None -> cursor t i n (chunk_end x size d) size).
Proof.
intros x. remember (chunk_count x size d) as count eqn:K. revert x K.
induction count as [count IH] using (well_founded_induction N.lt_wf_0).
intros x K s le cur. rewrite evaluate_eqn. cbn [evaluate_body]. rewrite ?fix_clock_evaluate.
rewrite (chunk_guard_eval s i n d full x size cur le fit unit).
destruct (N.leb_spec (x+d) size) as [more|done_].
- change (bool_decide (n2w 1 = (n2w 0 : word 64))) with false. cbn [negb].
assert (count_down : chunk_count x size d = chunk_count (x+d) size d + 1).
{ unfold chunk_count. replace (size-x) with ((size-(x+d))+1*d) by lia. rewrite N.div_add by lia; reflexivity. }
assert (end_next : chunk_end (x+d) size d = chunk_end x size d).
{ unfold chunk_end; rewrite count_down,N.mul_add_distr_l; lia. }
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; split; [lia|discriminate]|].
apply N.eqb_neq in C. destruct cur as [X Nw].
pose proof (counter_effect_sound i body d delta (dec_clock s) _ X) as D.
pose proof (counter_effect_sound n body 0 frame (dec_clock s) _ Nw) as Fr.
pose proof (source_cost_sound _ _ zero (dec_clock s)) as Cost.
destruct (evaluate (body,dec_clock s)) as [[r|] t] eqn:E.
+ destruct r; cbn [effect_post] in D; try contradiction;
try (exfalso; eapply no_break; eassumption);
cbn [clock dec_clock set_clock snd] in Cost; (split; [lia|discriminate]).
+ cbn [effect_post] in D,Fr. rewrite word_add_n2w in D; rewrite (proj1 WORD_ADD_0) in Fr.
specialize (IH (chunk_count (x+d) size d) ltac:(lia) (x+d) eq_refl t more (conj D Fr)).
destruct (evaluate (While _ _,t)) as [r u]. rewrite end_next in IH.
cbn [snd clock dec_clock set_clock] in Cost. split; [lia|tauto].
- change (bool_decide (n2w 0 = (n2w 0 : word 64))) with true. cbn [negb].
assert (end_here : chunk_end x size d = x) by
(unfold chunk_end,chunk_count; rewrite N.div_small by lia; lia).
split; [lia|rewrite end_here; auto].
Qed.

Theorem chunk_scan {F} i n body d full size
(pos : 0 < d) (fit : size+d < dimword 64) (unit : full = false -> d=1)
(delta : counter_effect i body = Some d) (frame : counter_effect n body = Some 0)
(zero : source_cost body = Some 0) (stores : store_body body = true) :
forall x (s : state 64 F), x <= size -> cursor s i n x size ->
let (r,t) := evaluate (While (chunk_guard i n d full) body,s) in
clock s <= chunk_count x size d + clock t /\
(r = None -> cursor t i n (chunk_end x size d) size).
Proof. apply chunk_scan_until_exit;try assumption;intros s t;apply store_body_break;exact stores. Qed.

Section Segments.
Context {F : Type}.
Definition segment i n size x (p : prog 64) cost y :=
forall s : state 64 F, cursor s i n x size ->
let (r,t) := evaluate (p,s) in
clock s <= cost + clock t /\ (r=None -> cursor t i n y size).

Lemma join_segment i n size x p a y q b z :
segment i n size x p a y -> segment i n size y q b z ->
segment i n size x (Seq p q) (a+b) z.
Proof.
intros P Q s C. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
specialize (P s C). destruct (evaluate (p,s)) as [[r|] t].
- split; [lia|discriminate].
- specialize (Q t (proj2 P eq_refl)). destruct (evaluate (q,t)); split; [lia|tauto].
Qed.

Lemma chunk_end_le x size d : x <= size -> chunk_end x size d <= size.
Proof.
intros X; unfold chunk_end,chunk_count; destruct (N.eq_dec d 0) as [->|NZ]; [lia|].
pose proof (N.div_mod (size-x) d NZ). nia.
Qed.

Definition chunk_checked i n d p :=
counter_effect i p = Some d /\ counter_effect n p = Some 0 /\
source_cost p = Some 0 /\ store_body p = true.

Lemma chunk_segment i n x size d full body : x <= size -> 0 < d ->
size+d < dimword 64 -> (full=false -> d=1) -> chunk_checked i n d body ->
segment i n size x (While (chunk_guard i n d full) body)
(chunk_count x size d) (chunk_end x size d).
Proof.
intros le pos fit small [D [Fr [Z S]]] s.
apply (chunk_scan i n body d full size pos fit small D Fr Z S x s le).
Qed.

Record scan_parts := {
alignment_test : exp 64;
wide_block : prog 64;
word_block : prog 64;
byte_block : prog 64;
last_byte : prog 64;
result_expr : exp 64
}.
Definition recover_scan (d : decl 64) :=
match d with Function f => match body f with
| Dec _ _ _ (Seq (If cond (Seq (While _ wide) (While _ word)) _)
(Seq (While _ bytes) (Seq (While _ last) (panLang.Return r)))) =>
Some (Build_scan_parts cond wide word bytes last r)
| _ => None end | _ => None end.

Definition chunk i n d body := While (chunk_guard i n d true) body.
Definition scan_suffix i n parts :=
Seq (chunk i n 8 (byte_block parts))
(Seq (While (chunk_guard i n 1 false) (last_byte parts)) (panLang.Return (result_expr parts))).
Definition scan_program i n parts : prog 64 :=
Dec i One (Const (n2w 0))
(Seq (If (alignment_test parts)
(Seq (chunk i n 32 (wide_block parts)) (chunk i n 8 (word_block parts))) panLang.Skip)
(scan_suffix i n parts)).

Definition suffix_cost x size := chunk_count x size 8 + chunk_count (chunk_end x size 8) size 1.
Definition scan_cost size :=
let y := chunk_end 0 size 32 in
N.max (chunk_count 0 size 32 + chunk_count y size 8 + suffix_cost (chunk_end y size 8) size)
(suffix_cost 0 size).

Lemma suffix_segment i n x size parts : x <= size -> size+32 < dimword 64 ->
chunk_checked i n 8 (byte_block parts) -> chunk_checked i n 1 (last_byte parts) ->
segment i n size x (scan_suffix i n parts) (suffix_cost x size) size.
Proof.
intros le fit B L. unfold scan_suffix,suffix_cost,chunk.
eapply join_segment; [apply chunk_segment; try assumption; lia || discriminate|].
rewrite <- (N.add_0_r (chunk_count (chunk_end x size 8) size 1)) at 1. eapply join_segment.
- apply chunk_segment; [apply chunk_end_le|..]; lia || assumption.
- intros s C. rewrite evaluate_eqn; cbn [evaluate_body]. destruct (eval _ _) as [v|];
[destruct (_ <=? _)|]; cbn [clock empty_locals set_locals]; (split; [lia|discriminate]).
Qed.

Lemma branch_segment i n size x guard yes no tail a b y :
segment i n size x (Seq yes tail) a y -> segment i n size x (Seq no tail) b y ->
segment i n size x (Seq (If guard yes no) tail) (N.max a b) y.
Proof.
intros A B s C. specialize (A s C). specialize (B s C).
rewrite evaluate_eqn in A,B |- *. cbn [evaluate_body] in A,B |- *.
rewrite !fix_clock_evaluate in A,B |- *.
rewrite (evaluate_eqn (If _ _ _)); cbn [evaluate_body].
destruct (eval s guard) as [[[w]|fs|nm fs]|]; try (split; [lia|discriminate]).
destruct (bool_decide (w=n2w 0)); cbn [negb].
- destruct (evaluate (no,s)) as [[r|] t]; [|destruct (evaluate (tail,t))]; split; [lia|tauto|lia|tauto].
- destruct (evaluate (yes,s)) as [[r|] t]; [|destruct (evaluate (tail,t))]; split; [lia|tauto|lia|tauto].
Qed.

Theorem scan_program_cost i n size parts : n <> i -> size+32 < dimword 64 ->
chunk_checked i n 32 (wide_block parts) -> chunk_checked i n 8 (word_block parts) ->
chunk_checked i n 8 (byte_block parts) -> chunk_checked i n 1 (last_byte parts) ->
forall s : state 64 F, has_word s n (n2w size) ->
clock s <= scan_cost size + clock (snd (evaluate (scan_program i n parts,s))).
Proof.
intros diff fit wide word bytes last s Nw.
set (y := chunk_end 0 size 32). set (z := chunk_end y size 8).
assert (Y : y <= size) by (apply chunk_end_le; lia).
assert (Z : z <= size) by (apply chunk_end_le; lia).
assert (checked : segment i n size 0
(Seq (If (alignment_test parts) (Seq (chunk i n 32 (wide_block parts)) (chunk i n 8 (word_block parts))) panLang.Skip)
(scan_suffix i n parts)) (scan_cost size) size).
{ unfold scan_cost. fold y z. apply branch_segment.
- eapply join_segment.
+ eapply join_segment; apply chunk_segment; try assumption; lia || discriminate.
+ apply suffix_segment; assumption.
- intros st C. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite fix_clock_evaluate.
rewrite (evaluate_eqn panLang.Skip); cbn [evaluate_body].
exact (suffix_segment _ _ _ _ _ (N.le_0_l _) fit bytes last st C). }
unfold scan_program. rewrite evaluate_eqn; cbn [evaluate_body eval].
destruct (bool_decide _); [|cbn [snd]; lia].
set (entry := set_locals _ s).
assert (cur : cursor entry i n 0 size).
{ unfold cursor,entry,has_word. cbn [set_locals locals]. rewrite !FLOOKUP_UPDATE.
destruct (decide (i=i)),(decide (i=n)); try congruence; split; [reflexivity|exact Nw]. }
specialize (checked entry cur).
destruct (evaluate (Seq _ _,entry)) as [r t]. cbn [snd clock set_locals]. exact (proj1 checked).
Qed.
End Segments.

Import string.
Import Ast.

Definition function_body (d : decl 64) :=
match d with Function f => body f | _ => panLang.Skip end.
Definition checked_scan d :=
match recover_scan d with None => False | Some parts =>
function_body d = scan_program (strlit "i") (strlit "n") parts /\
chunk_checked (strlit "i") (strlit "n") 32 (wide_block parts) /\
chunk_checked (strlit "i") (strlit "n") 8 (word_block parts) /\
chunk_checked (strlit "i") (strlit "n") 8 (byte_block parts) /\
chunk_checked (strlit "i") (strlit "n") 1 (last_byte parts)
end.

Example actual_scans : checked_scan guestFn_memcpy /\ checked_scan guestFn_memzero.
Proof. vm_compute; repeat split; reflexivity. Qed.

Theorem guest_scan_cost {F} d (s : state 64 F) size :
checked_scan d -> size+32 < dimword 64 -> has_word s (strlit "n") (n2w size) ->
clock s <= scan_cost size + clock (snd (evaluate (function_body d,s))).
Proof.
unfold checked_scan. destruct (recover_scan d) as [parts|]; [|contradiction].
intros [-> [A [B [C D]]]] fit Nw.
exact (scan_program_cost (strlit "i") (strlit "n") size parts ltac:(discriminate) fit A B C D s Nw).
Qed.




Lemma scan_cost_exact size : scan_cost size = size / 8 + size mod 8.
Proof.
unfold scan_cost,suffix_cost,chunk_end,chunk_count.
rewrite ?N.sub_0_r,?N.sub_0_l,?N.add_0_l,?N.div_1_r.
pose proof (N.div_mod size 32 ltac:(discriminate)) as split32.
pose proof (N.mod_lt size 32 ltac:(discriminate)) as r32.
pose proof (N.div_mod size 8 ltac:(discriminate)) as split8.
pose proof (N.mod_lt size 8 ltac:(discriminate)) as r8.
replace (size - 32 * (size/32)) with (size mod 32) by lia.
pose proof (N.div_mod (size mod 32) 8 ltac:(discriminate)) as inner.
pose proof (N.mod_lt (size mod 32) 8 ltac:(discriminate)) as small.
replace (size-(32*(size/32)+8*(size mod 32 / 8))) with ((size mod 32) mod 8) by lia.
rewrite (N.div_small ((size mod 32) mod 8) 8 small).
rewrite !N.mul_0_r,!N.add_0_r.
rewrite N.max_r; lia.
Qed.
End Qz3.

Module Qz4.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz0.
Open Scope N_scope.
Open Scope hol_string_scope.

(** Expand ordinary calls under a decreasing syntax/call depth. Running out
    of depth yields an unknown bound. The symbol table uses the same
    last-declaration-wins lookup as the evaluator. *)
Fixpoint extended_tree_cost {a} (extra_cost : prog a -> option N) (ds : list (decl a)) (depth : nat)
(p : prog a) : option N :=
match depth with
| O => source_cost p
| S k => match extra_cost p with
| Some n => Some n
| None => match p with
| Call (Some (_,None)) f _ | Call None f _ =>
match FLOOKUP (FUPDATE_LIST FEMPTY (functions ds)) f with
| Some (_, (q,_)) => option_map (N.add 1) (extended_tree_cost extra_cost ds k q)
| None => Some 0
end
| Call (Some (_,Some (_,(_,cont)))) f _ | DecCall _ _ f _ cont =>
match FLOOKUP (FUPDATE_LIST FEMPTY (functions ds)) f with
| Some (_, (q,_)) =>
match extended_tree_cost extra_cost ds k q, extended_tree_cost extra_cost ds k cont with
| Some m, Some n => Some (1+m+n)
| _, _ => None end
| None => Some 0
end
| Seq x y | If _ x y =>
match extended_tree_cost extra_cost ds k x, extended_tree_cost extra_cost ds k y with
| Some m, Some n => Some (match p with If _ _ _ => N.max m n
| _ => m+n end)
| _, _ => None end
| Dec _ _ _ q => extended_tree_cost extra_cost ds k q
| _ => source_cost p
end end
end.

Theorem extended_tree_cost_sound {a F} extra_cost ds
(extension_sound : forall p n, extra_cost p = Some n -> forall s : state a F,
code s = FUPDATE_LIST FEMPTY (functions ds) -> clock s <= n + clock (snd (evaluate (p,s)))) depth (p : prog a) n :
extended_tree_cost extra_cost ds depth p = Some n ->
forall s : state a F, code s = FUPDATE_LIST FEMPTY (functions ds) ->
clock s <= n + clock (snd (evaluate (p,s))).
Proof.
revert p n. induction depth as [|k IH]; intros p n H s C.
- apply source_cost_sound; exact H.
- cbn [extended_tree_cost] in H. destruct (extra_cost p) as [special|] eqn:rule.
{ injection H as <-; exact (extension_sound _ _ rule _ C). }
destruct p;
try (apply source_cost_sound; exact H).
+ rewrite evaluate_eqn; cbn [evaluate_body].
repeat match goal with
| |- context [match evaluate (?q, ?t) with _ => _ end] =>
pose proof (IH q n H t C) as B;
destruct (evaluate (q,t)); cbn [snd clock set_locals] in *
| |- context [match ?v with _ => _ end] => destruct v eqn:?
end; cbn [snd clock set_locals]; lia.
+ destruct (extended_tree_cost extra_cost ds k p1) as [m|] eqn:X; try discriminate.
destruct (extended_tree_cost extra_cost ds k p2) as [l|] eqn:Y; inversion H; subst.
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
pose proof (IH p1 m X s C) as B.
destruct (evaluate (p1,s)) as [[r|] t] eqn:T; cbn [snd] in *; [lia|].
pose proof (evaluate_code_invariant _ _ _ _ T) as CT.
specialize (IH p2 l Y t (eq_trans CT C)); lia.
+ destruct (extended_tree_cost extra_cost ds k p1) as [m|] eqn:X; try discriminate.
destruct (extended_tree_cost extra_cost ds k p2) as [l|] eqn:Y; inversion H; subst.
rewrite evaluate_eqn; cbn [evaluate_body].
pose proof (IH p1 m X s C); pose proof (IH p2 l Y s C).
split_matches; cbn [snd]; lia.
+ match goal with |- context [Call _ ?nm ?args] => rename nm into called; rename args into actuals end.
assert (cases : (exists dest tag slot h, o = Some (dest,Some (tag,(slot,h)))) \/
match o with Some (_,Some _) => False | _ => True end).
{ destruct o as [[dest [[tag [slot h]]|]]|]; [left; eauto 8|right; exact I|right; exact I]. }
destruct cases as [(dest & tag & slot & h & ->)|NH].
{ destruct (FLOOKUP (FUPDATE_LIST FEMPTY (functions ds)) called)
as [[params [q ret]]|] eqn:L.
- destruct (extended_tree_cost extra_cost ds k q) as [m|] eqn:Q; [|discriminate H].
destruct (extended_tree_cost extra_cost ds k h) as [b|] eqn:K; [|discriminate H].
injection H as <-. apply handled_call_cost.
+ intros vs p ls sh lookup. unfold lookup_code in lookup; rewrite C,L in lookup.
destruct (_ && _)%bool; [|discriminate lookup]. injection lookup as <- <- <-.
apply IH; [exact Q|exact C].
+ intros t Ct. apply IH; [exact K|now rewrite Ct].
- injection H as <-. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) actuals); [unfold lookup_code; rewrite C,L|];
cbn [snd]; lia. }
assert (HC : (match FLOOKUP (FUPDATE_LIST FEMPTY (functions ds)) called with
| Some (_, (q,_)) => option_map (N.add 1) (extended_tree_cost extra_cost ds k q)
| None => Some 0 end) = Some n).
{ destruct o as [[dest [handler|]]|]; try contradiction; exact H. }
clear H. rename HC into H.

destruct (FLOOKUP (FUPDATE_LIST FEMPTY (functions ds)) called)
as [[params [q ret]]|] eqn:L.
* destruct (extended_tree_cost extra_cost ds k q) as [m|] eqn:Q; inversion H; subst.
apply call_without_handler_cost; [exact NH|]. intros vs p ls sh E.
unfold lookup_code in E; rewrite C,L in E.
destruct (_ && _)%bool in E; inversion E; subst.
apply IH; [exact Q|exact C].
* inversion H; subst. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) actuals); [unfold lookup_code; rewrite C,L|];
cbn [snd]; lia.
+ match goal with |- context [DecCall _ _ ?nm ?args _] =>
rename nm into called; rename args into actuals end.
destruct (FLOOKUP (FUPDATE_LIST FEMPTY (functions ds)) called)
as [[params [q ret]]|] eqn:L.
* destruct (extended_tree_cost extra_cost ds k q) as [callee_ticks|] eqn:Q; try discriminate.
destruct (extended_tree_cost extra_cost ds k p) as [continuation_ticks|] eqn:K; try discriminate.
injection H as H; subst n.
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) actuals) as [vs|]; [|cbn [snd]; lia].
unfold lookup_code; rewrite C,L.
destruct (_ && _)%bool; [|cbn [snd]; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|].
apply N.eqb_neq in Z. rewrite fix_clock_evaluate.
match goal with |- context [evaluate (q,?entry)] =>
pose proof (IH q callee_ticks Q entry C) as B;
destruct (evaluate (q,entry)) as [r t] eqn:E;
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct end.
cbn [snd clock set_locals dec_clock set_clock] in B.
destruct r as [r|]; [destruct r|]; cbn [snd clock empty_locals set_locals];
try lia.
all: match goal with |- _ <= _ + ?z => change (clock s <= 1+callee_ticks+continuation_ticks+z) end; try lia.
destruct (_ && _)%bool; [|cbn [snd]; lia].
match goal with |- context [evaluate (p,?entry)] =>
pose proof (IH p continuation_ticks K entry (eq_trans Ct C)) as D;
destruct (evaluate (p,entry)) end.
cbn [snd clock set_var upd_locals set_locals] in *; lia.
* inversion H; subst. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) actuals); [unfold lookup_code; rewrite C,L|];
cbn [snd]; lia.
Qed.

















(** Separate a sequence into a checked prefix and a residual obligation.
    An early return from the prefix consumes no ticks in the suffix. *)
Fixpoint split_sequence {a} (count : nat) (p : prog a) : prog a * prog a :=
match count,p with
| S k, Seq x y =>
let (prefix,tail) := split_sequence k y in (Seq x prefix,tail)
| _, _ => (panLang.Skip,p)
end.

Lemma split_sequence_evaluate {a F} count (p : prog a) (s : state a F) :
let (prefix,tail) := split_sequence count p in
evaluate (p,s) = evaluate (Seq prefix tail,s).
Proof.
revert p s; induction count as [|k IH]; intros p s.
- cbn [split_sequence]. rewrite (evaluate_eqn (Seq panLang.Skip p)). cbn [evaluate_body]; rewrite fix_clock_evaluate, (evaluate_eqn panLang.Skip); reflexivity.
- destruct p; cbn [split_sequence];
try (rewrite (evaluate_eqn (Seq panLang.Skip _)); cbn [evaluate_body]; rewrite fix_clock_evaluate, (evaluate_eqn panLang.Skip);
reflexivity).
specialize (IH p2). destruct (split_sequence k p2) as [prefix tail].
rewrite (evaluate_eqn (Seq p1 p2)), (evaluate_eqn (Seq (Seq p1 prefix) tail)).
cbn [evaluate_body]; rewrite !fix_clock_evaluate.
rewrite (evaluate_eqn (Seq p1 prefix)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (evaluate (p1,s)) as [[r|] t]; [reflexivity|].
rewrite (IH t), (evaluate_eqn (Seq prefix tail)); cbn [evaluate_body];
rewrite fix_clock_evaluate; reflexivity.
Qed.

Definition main_body : prog 64 :=
match guestFn_main with Function f => body f | _ => panLang.Skip end.
End Qz4.

Module Qz5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.

Import Qz3.
Import string.
Import Ast.

Definition guest_table := FUPDATE_LIST FEMPTY (functions guestAst).

Example scan_code_lookup :
FLOOKUP guest_table (strlit "memzero") =
Some ([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)) /\
FLOOKUP guest_table (strlit "memcpy") =
Some ([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)).
Proof. vm_compute; split; reflexivity. Qed.

Local Opaque guest_table function_body.
Theorem memzero_call_cost {F} (s : state 64 F) dst len size :
code s = guest_table -> eval s len = Some (ValWord (n2w size)) ->
size+32 < dimword 64 ->
clock s <= 1 + scan_cost size + clock (snd (evaluate
(Call (Some (None,None)) (strlit "memzero") [dst;len],s))).
Proof.
intros C length fit. apply call_argument_cost; [exact Logic.I|].
intros vs p ls sh args lookup. cbn [extra.OPT_MMAP] in args. rewrite length in args.
destruct (eval s dst) as [v|]; [|discriminate]. injection args as <-.
unfold lookup_code in lookup. rewrite C,(proj1 scan_code_lookup) in lookup.
destruct (_ && _)%bool; [|discriminate]. injection lookup as <- <- <-.
apply (guest_scan_cost guestFn_memzero _ size); [exact (proj2 actual_scans)|exact fit|].
unfold has_word. cbn [set_locals locals]. reflexivity.
Qed.

Theorem memcpy_call_cost {F} (s : state 64 F) dst src len size :
code s = guest_table -> eval s len = Some (ValWord (n2w size)) ->
size+32 < dimword 64 ->
clock s <= 1 + scan_cost size + clock (snd (evaluate
(Call (Some (None,None)) (strlit "memcpy") [dst;src;len],s))).
Proof.
intros C length fit. apply call_argument_cost; [exact Logic.I|].
intros vs p ls sh args lookup. cbn [extra.OPT_MMAP] in args. rewrite length in args.
destruct (eval s dst) as [v|]; [|discriminate args].
destruct (eval s src) as [u|]; [|discriminate args]. injection args as <-.
unfold lookup_code in lookup. rewrite C,(proj2 scan_code_lookup) in lookup.
destruct (_ && _)%bool; [|discriminate]. injection lookup as <- <- <-.
apply (guest_scan_cost guestFn_memcpy _ size); [exact (proj1 actual_scans)|exact fit|].
unfold has_word. cbn [set_locals locals]. reflexivity.
Qed.

Local Transparent function_body.
(** The first call in keccak256 clears its 200-byte state. *)
Definition keccak_state_clear :=
match function_body guestFn_keccak256 with Dec _ _ _ (Seq call _) => call | _ => panLang.Skip end.

Example keccak_state_clear_bound {F} (s : state 64 F) : code s = guest_table ->
clock s <= 26 + clock (snd (evaluate (keccak_state_clear,s))).
Proof.
intro C. exact (memzero_call_cost s (Var Local (strlit "stp")) (Const (n2w 200))
200 C eq_refl ltac:(vm_compute; congruence)).
Qed.


Import Qz4.
Definition literal_scan (w : word 64) :=
if w2n w+32 <? dimword 64 then Some (1+scan_cost (w2n w)) else None.
Definition scan_rule (p : prog 64) :=
match p with
| Call (Some (None,None)) f args =>
if decide (f = strlit "memzero") then
match args with [_; Const w] => literal_scan w | _ => None end
else if decide (f = strlit "memcpy") then
match args with [_;_; Const w] => literal_scan w | _ => None end
else None
| _ => None end.

Lemma scan_rule_sound {F} p n : scan_rule p = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n + clock (snd (evaluate (p,s))).
Proof.
intro check. destruct p; try discriminate check. destruct o as [[[dest|] [handler|]]|]; try discriminate check.
cbn [scan_rule] in check. destruct (decide _) as [->|not_zero].
- destruct l as [|dst [|len rest]]; try discriminate check.
destruct len; try discriminate check. destruct rest; [|discriminate check].
unfold literal_scan in check. destruct (N.ltb_spec (w2n w+32) (dimword 64)); [|discriminate check].
injection check as <-; intros st C. apply (memzero_call_cost st dst (Const w) (w2n w)); [exact C|cbn [eval]; rewrite n2w_w2n; reflexivity|assumption].
- destruct (decide _) as [->|]; [|discriminate check].
destruct l as [|dst [|src [|len rest]]]; try discriminate check.
destruct len; try discriminate check. destruct rest; [|discriminate check].
unfold literal_scan in check. destruct (N.ltb_spec (w2n w+32) (dimword 64)); [|discriminate check].
injection check as <-; intros st C. apply (memcpy_call_cost st dst src (Const w) (w2n w)); [exact C|cbn [eval]; rewrite n2w_w2n; reflexivity|assumption].
Qed.

Local Transparent guest_table.
Local Opaque guestAst.





Local Transparent guestAst.
End Qz5.

Module Qz6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Lemma signed_literal_loop {F} i bound body stride ticks
(step : counter_effect i body = Some stride) (cost : source_cost body = Some ticks)
(positive : 0 < stride) (safe : w2n bound+(stride-1) < INT_MIN 64) :
forall s : state 64 F, current_index s i < INT_MIN 64 ->
clock s <= (1+ticks)*visits (w2n bound) stride (current_index s i) +
clock (snd (evaluate (While (Cmp Less (Var Local i) (Const bound)) body,s))).
Proof.
intros s valid. eapply guarded_counter_cost with (inv:=fun _ => True)
(admissible:=fun n => n < INT_MIN 64); try eassumption; try exact Logic.I.
- change (w2n bound+(stride-1) < 18446744073709551616). change (w2n bound+(stride-1) < 9223372036854775808) in safe. lia.
- intros; lia.
- intros st w _ small G nz. cbn [eval] in G.
destruct (FLOOKUP (locals st) i) as [[[idx]|fs|name fs]|] eqn:E; try discriminate G.
rewrite (index_of_word st i idx E) in small. cbn [ValWord word_cmp] in G.
rewrite word_lt_Zs in G. unfold Zs in G.
destruct (N.leb_spec (INT_MIN 64) (w2n idx)); [lia|].
destruct (N.leb_spec (INT_MIN 64) (w2n bound)); [lia|].
destruct (Z.ltb_spec (Z.of_N (w2n idx)) (Z.of_N (w2n bound)));
injection G as G; [exists idx; split; [exact E|lia]|congruence].
- intros; exact Logic.I.
- intros; now apply source_cost_sound.
Qed.

Definition signed_region i init bound body tail : prog 64 :=
Dec i One (Const init)
(Seq (While (Cmp Less (Var Local i) (Const bound)) body) tail).

Definition region_cost i (init bound : word 64) (body tail : prog 64) :=
match counter_effect i body,source_cost body,source_cost tail with
| Some stride,Some ticks,Some last =>
if (0 <? stride) && (w2n init <? INT_MIN 64) && (w2n bound+(stride-1) <? INT_MIN 64)
then Some ((1+ticks)*visits (w2n bound) stride (w2n init)+last) else None
| _,_,_ => None end.

Lemma signed_region_sound {F} i init bound body tail n :
region_cost i init bound body tail = Some n -> forall s : state 64 F,
clock s <= n + clock (snd (evaluate (signed_region i init bound body tail,s))).
Proof.
unfold region_cost. destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate].
destruct (source_cost body) as [ticks|] eqn:B; [|discriminate].
destruct (source_cost tail) as [last|] eqn:T; [|discriminate].
destruct (N.ltb_spec 0 stride); [|discriminate].
destruct (N.ltb_spec (w2n init) (INT_MIN 64)); [|discriminate].
destruct (N.ltb_spec (w2n bound+(stride-1)) (INT_MIN 64)); [|discriminate].
intros [= <-] s. unfold signed_region. rewrite evaluate_eqn. cbn [evaluate_body eval].
destruct (bool_decide _); [|cbn [snd]; lia].
set (entry := set_locals _ s).
assert (I : has_word entry i init).
{ unfold entry,has_word. cbn [set_locals locals]. rewrite FLOOKUP_UPDATE.
destruct (decide _); congruence. }
pose proof (index_of_word _ _ _ I) as idx.
pose proof (signed_literal_loop i bound body stride ticks D B ltac:(lia) ltac:(lia) entry ltac:(rewrite idx; assumption)) as W.
rewrite idx in W. change (clock entry) with (clock s) in W.
rewrite (evaluate_eqn (Seq _ _)). cbn [evaluate_body]. rewrite fix_clock_evaluate.
destruct (evaluate (While _ _,entry)) as [[r|] t]; cbn [snd clock set_locals] in *.
{ change (clock s <= (1+ticks)*visits (w2n bound) stride (w2n init)+last+clock t); lia. }
pose proof (source_cost_sound _ _ T t) as suffix.
destruct (evaluate (tail,t)) as [res final]; cbn [snd clock set_locals] in *; change (clock s <= (1+ticks)*visits (w2n bound) stride (w2n init)+last+clock final); lia.
Qed.

Fixpoint under_declarations {a} count (p : prog a) :=
match count,p with
| S k, Dec _ _ _ q => under_declarations k q
| _,_ => p end.

Lemma under_declarations_sound {a F} count (p : prog a) n :
(forall s : state a F, clock s <= n + clock (snd (evaluate (under_declarations count p,s)))) ->
forall s : state a F, clock s <= n + clock (snd (evaluate (p,s))).
Proof.
revert p; induction count as [|k IH]; intros p H s; [apply H|].
destruct p; try apply H. cbn [under_declarations] in H.
rewrite evaluate_eqn. cbn [evaluate_body]. destruct (eval s e) as [v|]; [|cbn; lia].
destruct (bool_decide _); [|cbn; lia].
specialize (IH _ H (set_locals (locals s |+ (m,v)) s)).
destruct (evaluate (p,_)); cbn [clock snd set_locals] in *; exact IH.
Qed.

Definition permutation := match guestFn_keccak_f1600 with Function f => body f | _ => panLang.Skip end.
Definition permutation_round_and_tail :=
match under_declarations 25 permutation with
| Dec _ _ _ (Seq (While _ round) tail) => (round,tail)
| _ => (panLang.Skip,panLang.Skip) end.

Example keccak_rounds_checked :
let (round,tail) := permutation_round_and_tail in
region_cost (strlit "r") (n2w 0) (n2w 24) round tail = Some 24.
Proof. vm_compute; reflexivity. Qed.

Theorem permutation_cost {F} (s : state 64 F) :
clock s <= 24 + clock (snd (evaluate (permutation,s))).
Proof.
apply (under_declarations_sound 25 permutation).
exact (signed_region_sound (strlit "r") (n2w 0) (n2w 24)
(fst permutation_round_and_tail) (snd permutation_round_and_tail) 24 keccak_rounds_checked).
Qed.

Import panProps.
Import Qz5.
Example permutation_lookup : FLOOKUP guest_table (strlit "keccak_f1600") =
Some ([(strlit "stp",One)],(permutation,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table permutation.

Lemma permutation_call_cost {F} (s : state 64 F) args :
code s = guest_table -> clock s <= 25 + clock (snd (evaluate
(Call (Some (None,None)) (strlit "keccak_f1600") args,s))).
Proof.
intro C. change 25 with (1+24). apply call_argument_cost; [exact Logic.I|].
intros vs p ls sh _ lookup. unfold lookup_code in lookup.
rewrite C,permutation_lookup in lookup.
destruct (_ && _)%bool; [|discriminate lookup]. injection lookup as <- <- <-. apply permutation_cost.
Qed.

Definition absorption := match guestFn_keccak_absorb_block with Function f => body f | _ => panLang.Skip end.
Definition absorption_parts :=
match absorption with
| Dec _ _ _ (Seq (If align (While _ x) (While _ y)) _) => (align,x,y)
| _ => (Const (n2w 0),panLang.Skip,panLang.Skip) end.

Theorem absorption_cost {F} (s : state 64 F) : code s = guest_table ->
clock s <= 42 + clock (snd (evaluate (absorption,s))).
Proof.
set (i := strlit "i"). set (x := snd (fst absorption_parts)).
set (y := snd absorption_parts). set (align := fst (fst absorption_parts)).
set (guard := Cmp Less (Var Local i) (Const (n2w 136 : word 64))).
set (call := Call (Some (None,None)) (strlit "keccak_f1600") [Var Local (strlit "stp")] : prog 64).
change absorption with (Dec i One (Const (n2w 0))
(Seq (If align (While guard x) (While guard y)) (Seq call (panLang.Return (Const (n2w 0)))))).
intro C. rewrite evaluate_eqn; cbn [evaluate_body eval].
destruct (bool_decide _); [|cbn [snd]; lia].
set (entry := set_locals _ s).
assert (idx : current_index entry i = 0).
{ apply (index_of_word entry i (n2w 0)). unfold entry,has_word.
cbn [set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _); congruence. }
assert (loop : forall p, counter_effect i p = Some 8 -> source_cost p = Some 0 ->
clock s <= 17 + clock (snd (evaluate (While guard p,entry)))).
{ intros p D B. pose proof (signed_literal_loop i (n2w 136) p 8 0 D B
ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) entry ltac:(rewrite idx; vm_compute; reflexivity)) as W.
rewrite idx in W; exact W. }
assert (branches : clock s <= 17 + clock (snd (evaluate (If align (While guard x) (While guard y),entry)))).
{ rewrite evaluate_eqn. cbn [evaluate_body]. destruct (eval entry align) as [[[w]|fs|nm fs]|]; try (change (clock s <= 17+clock s); lia).
destruct (bool_decide _); apply loop; reflexivity. }
rewrite (evaluate_eqn (Seq (If _ _ _) _)). cbn [evaluate_body]. rewrite fix_clock_evaluate.
destruct (evaluate (If _ _ _,entry)) as [[r|] t] eqn:E; cbn [snd clock set_locals] in *; [lia|].
assert (Ct : code t = guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ E); exact C).
pose proof (permutation_call_cost t [Var Local (strlit "stp")] Ct) as W. fold call in W.
rewrite (evaluate_eqn (Seq call _)). cbn [evaluate_body]. rewrite fix_clock_evaluate.
destruct (evaluate (call,t)) as [[r|] u]; cbn [snd clock set_locals] in *; [lia|].
rewrite (evaluate_eqn (panLang.Return _)); cbn [evaluate_body eval snd clock set_locals].
destruct (_ <=? _); change (clock s <= 42+clock u); lia.
Qed.
End Qz6.

Module Qz7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Example absorption_lookup : FLOOKUP guest_table (strlit "keccak_absorb_block") =
Some ([(strlit "stp",One);(strlit "blk",One)],(absorption,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table absorption.

Lemma absorb_call_cost {F} (s : state 64 F) args : code s = guest_table ->
clock s <= 43 + clock (snd (evaluate
(Call (Some (None,None)) (strlit "keccak_absorb_block") args,s))).
Proof.
intro C. change 43 with (1+42). apply call_argument_cost; [exact Logic.I|].
intros vs p ls sh _ lookup. unfold lookup_code in lookup.
rewrite C,absorption_lookup in lookup. destruct (_ && _)%bool; [|discriminate lookup].
injection lookup as <- <- <-. apply absorption_cost. exact C.
Qed.

Definition absorb_rule (p : prog 64) :=
match p with
| Call (Some (None,None)) f args =>
if decide (f=strlit "keccak_absorb_block") then Some 43 else scan_rule p
| _ => scan_rule p end.
Lemma absorb_rule_sound {F} p n : absorb_rule p = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n + clock (snd (evaluate (p,s))).
Proof.
destruct p; try apply scan_rule_sound. destruct o as [[[v|] [h|]]|]; try apply scan_rule_sound.
cbn [absorb_rule]. destruct (decide _) as [->|]; [intros [= <-] st C; now apply absorb_call_cost|apply scan_rule_sound].
Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Definition hash_tree := extended_tree_cost absorb_rule guestAst.
Theorem hash_tree_sound {F} depth p n : hash_tree depth p = Some n ->
forall s : state 64 F, code s = guest_table -> clock s <= n + clock (snd (evaluate (p,s))).
Proof. exact (extended_tree_cost_sound absorb_rule guestAst (@absorb_rule_sound F) depth p n). Qed.
Local Transparent guestAst.
Local Opaque guest_table.

Definition hash_body := function_body guestFn_keccak256.
Definition hash_parts :=
match hash_body with
| Dec _ _ _ (Seq _ (Dec _ _ _ (Seq (While guard loop) (Dec _ _ _ (Seq _ (Seq _ tail)))))) =>
(guard,loop,tail)
| _ => (Const (n2w 0),panLang.Skip,panLang.Skip) end.
Definition hash_tail := snd hash_parts.
Example hash_tail_checked : hash_tree 32 hash_tail = Some 48.
Proof. vm_compute; reflexivity. Qed.

Lemma seq_budget_at {F} (p q : prog 64) (s : state 64 F) m n :
clock s <= m + clock (snd (evaluate (p,s))) ->
(forall t, evaluate (p,s) = (None,t) -> clock t <= n + clock (snd (evaluate (q,t)))) ->
clock s <= m+n + clock (snd (evaluate (Seq p q,s))).
Proof.
rewrite (evaluate_eqn (Seq p q)). cbn [evaluate_body]. rewrite fix_clock_evaluate.
destruct (evaluate (p,s)) as [[r|] t]; cbn [snd]; intros B tail; [lia|].
specialize (tail _ eq_refl); lia.
Qed.

Lemma discard_call_locals {a F} (s t : state a F) f args :
evaluate (Call (Some (None,None)) f args,s) = (None,t) -> locals t = locals s.
Proof.
rewrite evaluate_eqn. cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate].
destruct (lookup_code _ _ _) as [[p [ls sh]]|]; [|discriminate].
destruct (clock s =? 0); [discriminate|]. rewrite fix_clock_evaluate. destruct (evaluate (p,_)) as [[r|] u]; [|discriminate].
destruct r; try discriminate. destruct (negb _); [discriminate|]. intros [= <-]; reflexivity.
Qed.

Definition hash_pad := Var Global (strlit "keccak_pad") : exp 64.
Definition local_arg name := Var Local (strlit name) : exp 64.
Definition discard name args := Call (Some (None,None)) (strlit name) args : prog 64.
Definition copy_remainder :=
discard "memcpy" [hash_pad;Op Add [local_arg "p";local_arg "i"];local_arg "rem"].
Definition pad_clear := discard "memzero" [hash_pad;Const (n2w 136)].

Lemma padded_hash_cost {F} (s : state 64 F) size :
code s = guest_table -> has_word s (strlit "rem") (n2w size) -> size < 136 ->
clock s <= 67 + scan_cost size + clock (snd (evaluate (Seq pad_clear (Seq copy_remainder hash_tail),s))).
Proof.
intros C rem small. replace (67+scan_cost size) with (18+(1+scan_cost size+48)) by lia.
apply seq_budget_at.
- exact (hash_tree_sound 2 pad_clear 18 eq_refl s C).
- intros t E. assert (Ct : code t = guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ E); exact C).
apply seq_budget_at.
+ apply (memcpy_call_cost t hash_pad (Op Add [local_arg "p";local_arg "i"]) (local_arg "rem") size Ct).
* change (FLOOKUP (locals t) (strlit "rem") = Some (ValWord (n2w size))). unfold pad_clear,discard in E.
rewrite (discard_call_locals _ _ _ _ E); exact rem.
* change (size+32 < 18446744073709551616); lia.
+ intros u A. apply (hash_tree_sound 32 hash_tail 48 hash_tail_checked).
rewrite (evaluate_code_invariant _ _ _ _ A); exact Ct.
Qed.

Lemma dec_word_budget {F} (s : state 64 F) i e p w n :
eval s e = Some (ValWord w) ->
(let t := set_locals (locals s |+ (i,ValWord w)) s in
clock t <= n + clock (snd (evaluate (p,t)))) ->
clock s <= n + clock (snd (evaluate (Dec i One e p,s))).
Proof.
intros E B. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite E.
destruct (bool_decide _); [|cbn [snd]; lia].
cbv zeta in B. destruct (evaluate (p,_)); exact B.
Qed.

Definition remainder_body := Dec (strlit "rem") One (Op Sub [local_arg "n";local_arg "i"])
(Seq pad_clear (Seq copy_remainder hash_tail)).
Lemma remainder_cost {F} (s : state 64 F) size :
code s = guest_table -> has_word s (strlit "n") (n2w size) ->
has_word s (strlit "i") (n2w 0) -> size < 136 ->
clock s <= 67+scan_cost size + clock (snd (evaluate (remainder_body,s))).
Proof.
intros C length idx small. unfold remainder_body. apply dec_word_budget with (w:=n2w size).
- cbn [local_arg eval extra.OPT_MMAP]. rewrite length,idx.
change (Some (ValWord (n2w size - n2w 0 : word 64)%w) = Some (ValWord (n2w size))). rewrite WORD_SUB_RZERO; reflexivity.
- cbv zeta. apply padded_hash_cost; [exact C| |exact small].
unfold has_word. cbn [set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _); congruence.
Qed.

Definition full_block_loop := While (fst (fst hash_parts)) (snd (fst hash_parts)).
Lemma short_input_skips_blocks {F} (s : state 64 F) size :
has_word s (strlit "n") (n2w size) -> has_word s (strlit "i") (n2w 0) -> size < 136 ->
evaluate (full_block_loop,s) = (None,s).
Proof.
intros length idx small.
assert (guard : eval s (fst (fst hash_parts)) = Some (ValWord (n2w 0))).
{ change (eval s (Cmp NotLower (local_arg "n") (increment (strlit "i") (n2w 136))) = Some (ValWord (n2w 0))).
cbn [eval local_arg]. rewrite length,(increment_eval _ _ _ _ idx).
change (Some (ValWord (if negb ((n2w size : word 64) <+ n2w 136)%w then n2w 1 else n2w 0)) = Some (ValWord (n2w 0 : word 64))).
rewrite word_lo_w2n,w2n_n2w. change (w2n (n2w 136 : word 64)) with 136.
rewrite N.mod_small by (change (size < 18446744073709551616); lia).
destruct (N.ltb_spec size 136); [reflexivity|lia]. }
unfold full_block_loop. rewrite evaluate_eqn; cbn [evaluate_body]. rewrite guard; reflexivity.
Qed.

Definition hash_index_scope := Dec (strlit "i") One (Const (n2w 0)) (Seq full_block_loop remainder_body).
Lemma hash_index_cost {F} (s : state 64 F) size :
code s = guest_table -> has_word s (strlit "n") (n2w size) -> size < 136 ->
clock s <= 67+scan_cost size + clock (snd (evaluate (hash_index_scope,s))).
Proof.
intros C length small. unfold hash_index_scope. apply dec_word_budget with (w:=n2w 0); [reflexivity|].
cbv zeta. set (t := set_locals _ s).
assert (idx : has_word t (strlit "i") (n2w 0)) by reflexivity || (unfold t,has_word; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity).
assert (len : has_word t (strlit "n") (n2w size)).
{ unfold t,has_word. cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; exact length. }
rewrite (evaluate_eqn (Seq _ _)). cbn [evaluate_body]. rewrite fix_clock_evaluate,(short_input_skips_blocks _ _ len idx small).
apply remainder_cost; assumption.
Qed.

Theorem short_hash_cost {F} (s : state 64 F) size :
code s = guest_table -> has_word s (strlit "n") (n2w size) -> size < 136 ->
clock s <= 93+scan_cost size + clock (snd (evaluate (hash_body,s))).
Proof.
intros C length small.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st"))
(Seq keccak_state_clear hash_index_scope)).
rewrite evaluate_eqn. cbn [evaluate_body]. destruct (eval s _) as [v|]; [|cbn [snd]; lia].
destruct (bool_decide _); [|cbn [snd]; lia].
set (entry := set_locals _ s).
assert (len : has_word entry (strlit "n") (n2w size)).
{ unfold entry,has_word; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; exact length. }
assert (B : clock entry <= 26+(67+scan_cost size) +
clock (snd (evaluate (Seq keccak_state_clear hash_index_scope,entry)))).
{ apply seq_budget_at; [now apply keccak_state_clear_bound|].
intros t E. apply hash_index_cost; [rewrite (evaluate_code_invariant _ _ _ _ E); exact C| |exact small].
unfold has_word. change keccak_state_clear with (discard "memzero" [local_arg "stp";Const (n2w 200)]) in E.
unfold discard in E. rewrite (discard_call_locals _ _ _ _ E); exact len. }
destruct (evaluate (Seq _ _,entry)); change (clock entry) with (clock s) in B.
cbn [snd clock set_locals] in *; lia.
Qed.

Local Transparent guest_table.
Example short_hash_lookup : FLOOKUP guest_table (strlit "keccak256") =
Some ([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table hash_body.

Theorem short_hash_call_cost {F} (s : state 64 F) input len out size :
code s = guest_table -> eval s len = Some (ValWord (n2w size)) -> size < 136 ->
clock s <= 94 + scan_cost size + clock (snd (evaluate (discard "keccak256" [input;len;out],s))).
Proof.
intros C L small. replace (94+scan_cost size) with (1+(93+scan_cost size)) by lia.
apply call_argument_cost; [exact Logic.I|]. intros vs p ls sh args lookup.
cbn [extra.OPT_MMAP] in args. rewrite L in args.
destruct (eval s input) as [v|]; [|discriminate args].
destruct (eval s out) as [o|]; [|discriminate args]. injection args as <-.
unfold lookup_code in lookup. rewrite C,short_hash_lookup in lookup.
destruct (_ && _)%bool; [|discriminate lookup]. injection lookup as <- <- <-.
apply short_hash_cost; [exact C| |exact small].
unfold has_word. cbn [locals set_locals]; reflexivity.
Qed.

Definition short_hash_rule (p : prog 64) :=
match p with
| Call (Some (None,None)) f args =>
if decide (f=strlit "keccak256") then
match args with [_;Const w;_] =>
if w2n w <? 136 then Some (94+scan_cost (w2n w)) else None
| _ => None end
else absorb_rule p
| _ => absorb_rule p end.

Lemma short_hash_rule_sound {F} p n : short_hash_rule p = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n + clock (snd (evaluate (p,s))).
Proof.
destruct p; try apply absorb_rule_sound. destruct o as [[[v|] [h|]]|]; try apply absorb_rule_sound.
cbn [short_hash_rule]. destruct (decide _) as [->|]; [|apply absorb_rule_sound].
intro ok. destruct l as [|src [|len rest]]; try discriminate ok.
destruct len; try discriminate ok. destruct rest as [|out rest]; [discriminate ok|]. destruct rest; [|discriminate ok].
destruct (N.ltb_spec (w2n w) 136); [|discriminate ok]. injection ok as <-.
intros st C. apply (short_hash_call_cost st src (Const w) out (w2n w) C); [cbn [eval]; now rewrite n2w_w2n|assumption].
Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Definition initializer_tree := extended_tree_cost short_hash_rule guestAst.
Theorem initializer_tree_sound {F} depth p n : initializer_tree depth p = Some n ->
forall s : state 64 F, code s = guest_table -> clock s <= n + clock (snd (evaluate (p,s))).
Proof. exact (extended_tree_cost_sound short_hash_rule guestAst (@short_hash_rule_sound F) depth p n). Qed.
Local Transparent guestAst.
End Qz7.

Module Qz8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Local Opaque guest_table guestAst.

Definition literal_product (e : exp 64) :=
match e with Panop Mul [Const x;Const y] => Some (x*y)%w | _ => None end.

Lemma literal_product_sound {F} e w : literal_product e = Some w ->
forall s : state 64 F, eval s e = Some (ValWord w).
Proof.
destruct e; try discriminate. destruct p; try discriminate. destruct l as [|x xs]; [discriminate|].
destruct x; try discriminate. destruct xs as [|y ys]; [discriminate|].
destruct y; try discriminate. destruct ys; [|discriminate]. intros [= <-] s. reflexivity.
Qed.

Definition product_clear (args : list (exp 64)) :=
match args with [dst;len] => match literal_product len with Some w => literal_scan w | _ => None end
| _ => None end.

Lemma product_clear_sound {F} args n : product_clear args = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n + clock (snd (evaluate (discard "memzero" args,s))).
Proof.
intro check. destruct args as [|dst [|len rest]]; try discriminate check. destruct rest; [|discriminate check].
cbn [product_clear] in check. destruct (literal_product len) as [w|] eqn:E; [|discriminate check].
unfold literal_scan in check. destruct (N.ltb_spec (w2n w+32) (dimword 64)); [|discriminate check].
injection check as <-. intros s C. apply (memzero_call_cost s dst len (w2n w) C); [rewrite n2w_w2n; now apply literal_product_sound|assumption].
Qed.

Definition initialized_cost i (init bound : word 64) body tail :=
match counter_effect i body,source_cost body,initializer_tree 128 tail with
| Some stride, Some ticks, Some last =>
if (0 <? stride) && (w2n init <? INT_MIN 64) && (w2n bound+(stride-1) <? INT_MIN 64)
then Some ((1+ticks)*visits (w2n bound) stride (w2n init)+last) else None
| _,_,_ => None end.

Lemma initialized_cost_sound {F} i init bound body tail n :
initialized_cost i init bound body tail = Some n -> forall s : state 64 F, code s = guest_table ->
clock s <= n+clock (snd (evaluate (signed_region i init bound body tail,s))).
Proof.
intro check. unfold initialized_cost in check. destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (source_cost body) as [ticks|] eqn:B; [|discriminate check].
destruct (initializer_tree 128 tail) as [last|] eqn:T; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check].
destruct (N.ltb_spec (w2n init) (INT_MIN 64)); [|discriminate check].
destruct (N.ltb_spec (w2n bound+(stride-1)) (INT_MIN 64)); [|discriminate check].
injection check as <-. intros s C. unfold signed_region. apply dec_word_budget with (w:=init); [reflexivity|].
cbv zeta. set (entry := set_locals _ s).
assert (I : has_word entry i init).
{ unfold entry,has_word. cbn [set_locals locals]. rewrite FLOOKUP_UPDATE. destruct (decide _); congruence. }
pose proof (index_of_word _ _ _ I) as idx. apply seq_budget_at.
- pose proof (signed_literal_loop i bound body stride ticks D B ltac:(lia) ltac:(lia)
entry ltac:(rewrite idx; assumption)) as W. rewrite idx in W. exact W.
- intros t E. apply (initializer_tree_sound 128 tail last T).
rewrite (evaluate_code_invariant _ _ _ _ E); exact C.
Qed.

Definition fixed_loop (p : prog 64) :=
match p with
| Dec i One (Const init) (Seq (While (Cmp Less (Var Local j) (Const bound)) body) tail) =>
if decide (i=j) then initialized_cost i init bound body tail else None
| _ => None end.

Lemma fixed_loop_sound {F} p n : fixed_loop p = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n+clock (snd (evaluate (p,s))).
Proof.
intro check. unfold fixed_loop in check.
repeat match type of check with
| (match ?v with _ => _ end) = Some _ => destruct v; try discriminate check
end.
subst. now apply initialized_cost_sound.
Qed.

Definition product_rule (p : prog 64) :=
match p with
| Call (Some (None,None)) f args => if decide (f=strlit "memzero") then product_clear args else None
| _ => None end.

Lemma product_rule_sound {F} p n : product_rule p = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n+clock (snd (evaluate (p,s))).
Proof.
intro H. destruct p; try discriminate H. destruct o as [[[v|] [h|]]|]; try discriminate H.
cbn [product_rule] in H. destruct (decide _) as [->|]; [|discriminate H].
exact (product_clear_sound _ _ H).
Qed.

Definition init_rule p :=
match fixed_loop p with Some n => Some n | None =>
match product_rule p with Some n => Some n | None => short_hash_rule p end end.
Lemma init_rule_sound {F} p n : init_rule p = Some n -> forall s : state 64 F,
code s = guest_table -> clock s <= n+clock (snd (evaluate (p,s))).
Proof.
unfold init_rule. destruct (fixed_loop p) eqn:L; [intros [= <-]; exact (fixed_loop_sound _ _ L)|].
destruct (product_rule p) eqn:P; [intros [= <-]; exact (product_rule_sound _ _ P)|apply short_hash_rule_sound].
Qed.
Local Transparent guest_table.
Definition startup_tree := extended_tree_cost init_rule guestAst.
Theorem startup_tree_sound {F} depth p n : startup_tree depth p = Some n ->
forall s : state 64 F, code s = guest_table -> clock s <= n+clock (snd (evaluate (p,s))).
Proof. exact (extended_tree_cost_sound init_rule guestAst (@init_rule_sound F) depth p n). Qed.
Local Transparent guestAst.
Definition startup_prefix := fst (split_sequence 14 main_body).






Local Opaque main_body startup_tree guest_table.
End Qz8.

Module Qz9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Fixpoint returns_literal (w : word 64) (p : prog 64) : bool :=
match p with
| panLang.Return (Const v) => bool_decide (v=w)
| Seq l r => returns_literal w l && returns_literal w r
| Raise _ _ | ShMemStore _ _ _ | ExtCall _ _ _ _ _ | StoreByte _ _ | Call (Some (None,None)) _ _ => true
| _ => false
end.

Lemma returns_literal_sound {F} w p : returns_literal w p = true ->
forall (s t : state 64 F) v, evaluate (p,s) = (Some (panSem.Return v),t) -> v = ValWord w.
Proof.
induction p; intro H; try discriminate H; intros s t v E; rewrite evaluate_eqn in E;
cbn [evaluate_body] in E; rewrite ?fix_clock_evaluate in E.
all: try solve [
cbn [sh_mem_store] in E;
repeat first [discriminate E | progress unfold sh_mem_store in E |
match type of E with (match ?x with _ => _ end) = _ => destruct x end]].
- cbn [returns_literal] in H. apply Bool.andb_true_iff in H as [L R].
destruct (evaluate (p1,s)) as [[r|] u] eqn:A; [injection E as -> ->; eapply IHp1; eassumption|eapply IHp2; eassumption].
- destruct o as [[[dest|] [handler|]]|]; try discriminate H.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate E].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|discriminate E].
destruct (clock s =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate (q,_)) as [[r|] u]; try discriminate E; destruct r; try discriminate E.
destruct (negb _); discriminate E.
- destruct e; try discriminate H. cbn [returns_literal] in H. apply (proj1 (bool_decide_spec _)) in H. subst.
cbn [eval] in E. destruct (_ <=? _); [injection E as <- _; reflexivity|discriminate E].
Qed.

Definition serializer := function_body guestFn_serialize_result.
Example serializer_result : returns_literal (n2w 43) serializer = true.
Proof. reflexivity. Qed.



Example output_code_lookup :
FLOOKUP guest_table (strlit "output_write") =
Some ([(strlit "src",One);(strlit "n",One)],(function_body guestFn_output_write,One)) /\
FLOOKUP guest_table (strlit "serialize_result") =
Some ([(strlit "out",One);(strlit "root",One);(strlit "succ",One);
(strlit "chain_id",One);(strlit "schema_id",One)],(serializer,One)).
Proof. vm_compute; split; reflexivity. Qed.
Local Opaque guest_table serializer.







Definition decode_handler := match snd (split_sequence 14 main_body) with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Dec _ _ _
(Seq (Call (Some (_,Some (_,(_,h)))) _ _) _))))) => h
| _ => panLang.Skip end.
Definition error_path := match decode_handler with
| DecCall _ _ _ _ (Seq st (Seq output halt)) => (st,output,halt)
| _ => (panLang.Skip,panLang.Skip,panLang.Skip) end.

Definition output_sequence st halt :=
Seq st (Seq (discard "output_write" [local_arg "out";increment (strlit "n") (n2w 1)]) halt).







Definition success_output := match snd (split_sequence 14 main_body) with
| DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Dec _ _ _
(Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ finish)))))))) => finish
| _ => panLang.Skip end.
Definition success_parts := match success_output with
| DecCall _ _ _ args (Seq st (Seq _ halt)) => (args,st,halt)
| _ => ([],panLang.Skip,panLang.Skip) end.
End Qz9.

Module Qza.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qz9.

Local Opaque guestAst guest_table.
Definition guest_budget {F} (p : prog 64) (cost : N) := forall s : state 64 F,
code s = guest_table -> clock s <= cost+clock (snd (evaluate (p,s))).
Definition callee_budget {F} f cost := forall (args : list (panSem.v 64)) p ls sh,
lookup_code guest_table f args = Some (p,(ls,sh)) -> @guest_budget F p cost.

Lemma checked_callee {F} f params body ret m :
FLOOKUP guest_table f = Some (params,(body,ret)) -> @guest_budget F body m ->
@callee_budget F f m.
Proof.
intros decl B args p ls sh E. unfold lookup_code in E. rewrite decl in E.
destruct (_ && _)%bool; [|discriminate E]. injection E as <- <- <-. exact B.
Qed.

Local Transparent guest_table guestAst.
Example alloc_declaration : FLOOKUP guest_table (strlit "alloc") =
Some ([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Lemma alloc_budget {F} : @callee_budget F (strlit "alloc") 2.
Proof.
apply (checked_callee _ _ _ _ _ alloc_declaration).
exact (startup_tree_sound 16 (function_body guestFn_alloc) 2 eq_refl).
Qed.
Local Opaque guest_table.

Lemma binding_budget {F} key shape f args tail m n :
@callee_budget F f m -> @guest_budget F tail n ->
@guest_budget F (DecCall key shape f args tail) (1+m+n).
Proof.
intros callee cont s C. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|cbn [snd]; lia]. rewrite C.
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|cbn [snd]; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
rewrite fix_clock_evaluate. specialize (callee _ _ _ _ L (set_locals ls (dec_clock s)) C).
destruct (evaluate (p,_)) as [[r|] t] eqn:E;
cbn [snd clock set_locals dec_clock set_clock] in callee.
2: cbn [snd]; lia.
destruct r; try (cbn [clock snd set_locals empty_locals]; lia).
destruct (_ && _)%bool; [|cbn [snd]; lia].
match goal with |- context [evaluate (tail,?entry)] =>
specialize (cont entry (eq_trans (evaluate_code_invariant _ _ _ _ E) C));
destruct (evaluate (tail,entry)) end.
cbn [snd clock set_var set_locals] in *; lia.
Qed.

Lemma sequence_budget {F} p q m n : @guest_budget F p m -> @guest_budget F q n ->
@guest_budget F (Seq p q) (m+n).
Proof. intros P Q s C. apply seq_budget_at; [exact (P _ C)|].
intros t E. apply Q; rewrite (evaluate_code_invariant _ _ _ _ E); exact C. Qed.

Lemma declaration_budget {F} i sh e p n : @guest_budget F p n -> @guest_budget F (Dec i sh e p) n.
Proof. intros P s C. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s e) as [v|]; [|cbn [snd]; lia]. destruct (bool_decide _); [|cbn [snd]; lia].
specialize (P (set_locals (locals s |+ (i,v)) s) C). destruct (evaluate (p,_)); exact P.
Qed.




Lemma caught_budget {F} dest tag slot handler f args m n : @callee_budget F f m ->
@guest_budget F handler n ->
@guest_budget F (Call (Some (dest,Some (tag,(slot,handler)))) f args) (1+m+n).
Proof. intros P H s C. apply handled_call_cost.
- intros vs p ls sh L. rewrite C in L. exact (P _ _ _ _ L (set_locals ls (dec_clock s)) C).
- intros t E. apply H; now rewrite E.
Qed.

Definition input_call := Call (Some (Some (Local,strlit "si"),Some (strlit "SszErr",
(strlit "err_code",decode_handler)))) (strlit "decode_host_input") [] : prog 64.
Definition verify_call := DecCall (strlit "succ") One (strlit "verify_stateless_new_payload")
[local_arg "si"] success_output.
Definition after_decode := DecCall (strlit "root") One (strlit "alloc") [Const (n2w 32)]
(Seq (discard "htr_new_payload_request" [local_arg "si";local_arg "root"]) verify_call).
Definition clear_z32 := discard "memzero" [local_arg "z32";Const (n2w 32)].
Definition main_work := DecCall (strlit "out") One (strlit "alloc") [Const (n2w 256)]
(DecCall (strlit "z32") One (strlit "alloc") [Const (n2w 32)]
(Seq clear_z32 (Dec (strlit "si") One (Const (n2w 0))
(Dec (strlit "err_code") One (Const (n2w 0)) (Seq input_call after_decode))))).
End Qza.

Module Qzb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qz9.

Local Opaque guestAst guest_table.
Import Qza.
Local Opaque guestAst guest_table.

Definition literal_limit (e : exp 64) :=
match e with Const w => w2n w | _ => dimword 64-1 end.
Lemma literal_limit_sound {F} (s : state 64 F) e w :
eval s e = Some (ValWord w) -> w2n w <= literal_limit e.
Proof.
destruct e; cbn [literal_limit]; try (intros _; pose proof (w2n_lt w); lia).
cbn [eval]; intros [= ->]; lia.
Qed.

Definition counter_price i limit body b :=
match counter_effect i body with
| Some stride => if (0 <? stride) && (limit+(stride-1) <? dimword 64)
then Some ((1+b)*visits limit stride 0) else None
| None => None end.

Lemma unsigned_loop_price_sound {F} i rhs body b n :
@guest_budget F body b -> counter_price i (literal_limit rhs) body b = Some n ->
@guest_budget F (While (Cmp Lower (Var Local i) rhs) body) n.
Proof.
intros B check. unfold counter_price in check. destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check].
destruct (N.ltb_spec (literal_limit rhs+(stride-1)) (dimword 64)); [|discriminate check].
injection check as <-. intros s C.
pose proof (counter_loop_cost i rhs body stride (literal_limit rhs) b (fun t : state 64 F => code t = guest_table)
D ltac:(assumption) ltac:(assumption) (fun st w _ E => literal_limit_sound st _ _ E)
ltac:(intros st t G E; exact (eq_trans (evaluate_code_invariant _ _ _ _ E) G))
(fun st G => B (dec_clock st) G) s C) as bounded.
eapply N.le_trans; [exact bounded|]. apply N.add_le_mono_r, N.mul_le_mono_l.
unfold visits. apply N.Div0.div_le_mono; lia.
Qed.

Lemma signed_loop_price_sound {F} i rhs body b n :
@guest_budget F body b -> counter_price i (signed_limit rhs) body b = Some n ->
@guest_budget F (While (Cmp Less (Var Local i) rhs) body) n.
Proof.
intros B check. unfold counter_price in check.
destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check].
destruct (N.ltb_spec (signed_limit rhs+(stride-1)) (dimword 64)); [|discriminate check].
injection check as <-. intros s C.
pose proof (ordered_counter_cost signed_index i (Cmp Less (Var Local i) rhs) body stride
(signed_limit rhs) b (fun t : state 64 F => code t = guest_table) D ltac:(assumption)
(fun w L => signed_index_step w stride (signed_limit rhs) L ltac:(assumption))
(fun _ => True) (fun _ _ => Logic.I)
(fun t w _ _ E nz => signed_guard_taken t i rhs w E nz)
(fun t u G E => eq_trans (evaluate_code_invariant _ _ _ _ E) G)
(fun t G => B (dec_clock t) G) s C Logic.I) as bounded.
eapply N.le_trans; [exact bounded|]. apply N.add_le_mono_r,N.mul_le_mono_l.
unfold visits; apply N.Div0.div_le_mono; lia.
Qed.

Definition summary_map := fmap mlstring N.
Definition summaries_sound {F} (m : summary_map) :=
forall f b, FLOOKUP m f = Some b -> @callee_budget F f b.

Definition both_cost (op : N -> N -> N) (l r : option N) :=
match l,r with Some m,Some n => Some (op m n) | _,_ => None end.

Fixpoint summarize (m : summary_map) (p : prog 64) : option N :=
match init_rule p with Some b => Some b | None =>
match p with
| Seq l r => both_cost N.add (summarize m l) (summarize m r)
| If _ l r => both_cost N.max (summarize m l) (summarize m r)
| Dec _ _ _ q => summarize m q
| DecCall _ _ f _ tail | Call (Some (_,Some (_,(_,tail)))) f _ =>
both_cost (fun b n => 1+b+n) (FLOOKUP m f) (summarize m tail)
| Call _ f _ => option_map (N.add 1) (FLOOKUP m f)
| While (Cmp Less (Var Local i) rhs) body =>
match summarize m body with Some b => counter_price i (signed_limit rhs) body b | None => None end
| While (Cmp Lower (Var Local i) rhs) body =>
match summarize m body with Some b => counter_price i (literal_limit rhs) body b | None => None end
| _ => source_cost p end end.

Lemma test_budget {F} g l r m n : @guest_budget F l m -> @guest_budget F r n ->
@guest_budget F (If g l r) (N.max m n).
Proof.
intros L R s C. specialize (L _ C); specialize (R _ C).
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s g) as [[[v]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (bool_decide _); cbn [negb]; lia.
Qed.

Local Opaque init_rule source_cost.
Theorem summarize_sound {F} m (sound : @summaries_sound F m) p n :
summarize m p = Some n -> @guest_budget F p n.
Proof.
revert p n. fix IH 1. intros p bound check. destruct p; cbn [summarize] in check.
all: match type of check with context [init_rule ?q] =>
destruct (init_rule q) as [special|] eqn:price; [injection check as <-; exact (init_rule_sound _ _ price)|] end.
all: try solve [intros s _; exact (source_cost_sound _ _ check s)].
- apply declaration_budget, IH; exact check.
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply sequence_budget; [apply IH; exact X|apply IH; exact Y].
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply test_budget; [apply IH; exact X|apply IH; exact Y].
- destruct e; try discriminate check. destruct c; try discriminate check;
destruct e1; try discriminate check; destruct v; try discriminate check;
destruct (summarize m p) as [b|] eqn:B; try discriminate check.
all: first [eapply signed_loop_price_sound|eapply unsigned_loop_price_sound]; [apply IH; exact B|exact check].
- destruct (FLOOKUP m m0) as [b|] eqn:B.
+ destruct o as [[dest [[tag [slot h]]|]]|].
* destruct (summarize m h) as [k|] eqn:K; [|discriminate check].
injection check as <-. apply caught_budget; [exact (sound _ _ B)|].
apply IH; exact K.
* injection check as <-. intros s C. apply call_without_handler_cost; [exact Logic.I|].
intros vs q ls sh E. rewrite C in E. exact (sound _ _ B _ _ _ _ E (set_locals ls (dec_clock s)) C).
* injection check as <-. intros s C. apply call_without_handler_cost; [exact Logic.I|].
intros vs q ls sh E. rewrite C in E. exact (sound _ _ B _ _ _ _ E (set_locals ls (dec_clock s)) C).
+ destruct o as [[dest [[tag [slot h]]|]]|]; discriminate check.
- match type of check with context [FLOOKUP m ?called] => destruct (FLOOKUP m called) as [b|] eqn:B end; [|discriminate check].
destruct (summarize m p) as [k|] eqn:K; [|discriminate check]. injection check as <-.
apply binding_budget; [exact (sound _ _ B)|apply IH; exact K].
Qed.

Definition add_summary (m : summary_map) (f : mlstring) :=
match FLOOKUP m f with Some _ => m | None =>
match FLOOKUP guest_table f with
| Some (_, (body,_)) => match summarize m body with
| Some b => m |+ (f,b) | None => m end
| None => m end end.

Lemma add_summary_sound {F} m f : @summaries_sound F m -> @summaries_sound F (add_summary m f).
Proof.
intro S. unfold add_summary. destruct (FLOOKUP m f); [exact S|].
destruct (FLOOKUP guest_table f) as [[params [body ret]]|] eqn:L; [|exact S].
destruct (summarize m body) eqn:B; [|exact S]. intros g price E. rewrite FLOOKUP_UPDATE in E.
destruct (decide _) as [->|other].
- injection E as <-. exact (checked_callee _ _ _ _ _ L (summarize_sound _ S _ _ B)).
- exact (S _ _ E).
Qed.

Definition summary_pass m (ds : list (decl 64)) := fold_left (fun acc d => match d with
| Function f => add_summary acc (name f) | _ => acc end) ds m.
Lemma summary_pass_sound {F} ds m : @summaries_sound F m -> @summaries_sound F (summary_pass m ds).
Proof.
revert m; induction ds as [|d ds IH]; intros m S; [exact S|].
apply IH; destruct d; try exact S. apply add_summary_sound; exact S.
Qed.
Fixpoint guest_summaries (passes : nat) := match passes with
| O => FEMPTY | S k => summary_pass (guest_summaries k) guestAst end.
Theorem guest_summaries_checked {F} passes : @summaries_sound F (guest_summaries passes).
Proof.
induction passes; [intros f b E; discriminate E|apply summary_pass_sound; exact IHpasses].
Qed.

Local Transparent guest_table guestAst source_cost init_rule.
Definition summary_coverage (m : summary_map) :=
fold_left (fun count d => match d with Function f =>
match FLOOKUP m (name f) with Some _ => 1+count | None => count end | _ => count end) guestAst 0.
End Qzb.

Module Qzc.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



(** A step visits a source statement or an expression node. Each expression
    operand is charged even on a path that faults during operand evaluation. *)
Fixpoint operand_steps (e : exp 64) : N :=
let sum xs := fold_right (fun x k => operand_steps x + k) 0 xs in
match e with
| panLang.RStruct xs | Op _ xs | Panop _ xs => 1+sum xs
| panLang.NStruct _ fields => 1+fold_right (fun field k => operand_steps (snd field)+k) 0 fields
| RField _ x | NField _ x | panLang.Load _ x | Load32 x | LoadByte x => 1+operand_steps x
| Cmp _ x y | panLang.Shift _ x y => 1+operand_steps x+operand_steps y
| _ => 1 end.

Definition statement_steps (p : prog 64) : N := 1+match p with
| Dec _ _ e _ | Assign _ _ e | If e _ _ | While e _ | Raise _ e | panLang.Return e
| ShMemLoad _ _ _ e => operand_steps e
| Store e v | Store32 e v | StoreByte e v | ShMemStore _ e v => operand_steps e+operand_steps v
| Primitive _ _ xs | Call _ _ xs | DecCall _ _ _ xs _ =>
fold_right (fun x k => operand_steps x+k) 0 xs
| ExtCall _ x y z t => operand_steps x+operand_steps y+operand_steps z+operand_steps t
| _ => 0 end.

Definition sum_grades l r := both_cost N.add l r.
Definition prefix_grade n := option_map (N.add n).
Fixpoint block_bound (charge : prog 64 -> N) (p : prog 64) : option N :=
prefix_grade (charge p) (match p with
| Dec _ _ _ q => block_bound charge q
| Seq x y => sum_grades (block_bound charge x) (block_bound charge y)
| If _ x y => both_cost N.max (block_bound charge x) (block_bound charge y)
| While _ _ | Call _ _ _ | DecCall _ _ _ _ _ => None
| _ => Some 0 end).

(** The dynamic grade follows the same branch, declaration, and sequencing
    decisions as panSem.evaluate. The local charge is a parameter so this
    rule can also be instantiated with costs for a compiler pass. *)
Fixpoint block_run {F} (charge : prog 64 -> N) (p : prog 64) (s : state 64 F) : option N :=
prefix_grade (charge p) (match p with
| Dec x sh e q => match eval s e with
| Some v => if bool_decide (sh=shape_of v) then block_run charge q (set_locals (locals s |+ (x,v)) s) else Some 0
| None => Some 0 end
| Seq x y => match evaluate (x,s) with
| (None,t) => sum_grades (block_run charge x s) (block_run charge y t)
| _ => block_run charge x s end
| If e x y => match eval s e with
| Some (Val (Word w)) => if negb (bool_decide (w=n2w 0)) then block_run charge x s else block_run charge y s
| _ => Some 0 end
| While _ _ | Call _ _ _ | DecCall _ _ _ _ _ => None
| _ => Some 0 end).

Theorem block_bound_sound {F} charge p n :
block_bound charge p = Some n -> forall s : state 64 F,
exists k, block_run charge p s = Some k /\ k <= n.
Proof.
revert n. induction p; try rename n into fname; intros n H st; cbn [block_bound prefix_grade] in H; try discriminate H;
cbn [block_run prefix_grade]; try solve [injection H as <-; eexists; split; [reflexivity|lia]].
- destruct (block_bound charge p) as [subcost|] eqn:B; [|discriminate H]; injection H as <-.
destruct (eval st e) as [value|]; [destruct (bool_decide _)|]; try (eexists; split; [reflexivity|lia]).
destruct (IHp _ eq_refl (set_locals (locals st |+ (m,value)) st)) as [k [-> le]].
eexists; split; [reflexivity|lia].
- destruct (block_bound charge p1) as [a|], (block_bound charge p2) as [b|]; try discriminate H.
injection H as <-. destruct (IHp1 _ eq_refl st) as [x [X le]].
destruct (evaluate (p1,st)) as [[r|] t]; rewrite X; [eexists; split; [reflexivity|lia]|].
destruct (IHp2 _ eq_refl t) as [y [-> ly]]. eexists; split; [reflexivity|lia].
- destruct (block_bound charge p1) as [a|], (block_bound charge p2) as [b|]; try discriminate H.
injection H as <-. destruct (eval st e) as [[[w]|fs|nm fs]|]; try (eexists; split; [reflexivity|lia]).
destruct (negb _); [destruct (IHp1 _ eq_refl st) as [k [-> L]]|destruct (IHp2 _ eq_refl st) as [k [-> L]]];
eexists; split; [reflexivity|lia|reflexivity|lia].
Qed.
End Qzc.

Module Qzd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qzb.
Local Opaque guest_table guestAst.

Theorem signed_length_loop {F} i nvar body bound b (s : state 64 F) :
counter_effect i body = Some 1 -> counter_effect nvar body = Some 0 ->
@guest_budget F body b -> code s = guest_table ->
has_word s i (n2w 0) -> has_word s nvar bound ->
clock s <= (1+b)*w2n bound + clock (snd (evaluate
(While (Cmp Less (Var Local i) (Var Local nvar)) body,s))).
Proof.
intros D K P C start len. set (limit := signed_index bound).
assert (safe : limit+(1-1) < dimword 64).
{ rewrite N.add_0_r. apply N.mod_lt; discriminate. }
pose proof (ordered_counter_cost signed_index i (Cmp Less (Var Local i) (Var Local nvar))
body 1 limit b (fun t : state 64 F => code t = guest_table /\ has_word t nvar bound)
D eq_refl (fun w L => signed_index_step w 1 limit L safe)
(fun _ => True) (fun _ _ => Logic.I)) as rule.
assert (taken : forall (t : state 64 F) w, code t = guest_table /\ has_word t nvar bound -> True ->
eval t (Cmp Less (Var Local i) (Var Local nvar)) = Some (ValWord w) -> w <> n2w 0 ->
exists idx, has_word t i idx /\ signed_index idx < limit).
{ intros t w [_ L] _ G nz. cbn [eval] in G. rewrite L in G.
destruct (FLOOKUP (locals t) i) as [[[idx]|fs|nm fs]|] eqn:I; try discriminate G.
cbn [ValWord word_cmp] in G. rewrite word_lt_Zs in G.
destruct (Z.ltb_spec (Zs idx) (Zs bound)); injection G as <-; [|congruence].
exists idx; split; [exact I|]. unfold limit. pose proof (signed_index_Z idx).
pose proof (signed_index_Z bound). lia. }
specialize (rule taken). assert (keep : forall t u : state 64 F,
code t = guest_table /\ has_word t nvar bound -> evaluate (body,dec_clock t) = (None,u) ->
code u = guest_table /\ has_word u nvar bound).
{ intros t u [ct L] E. split; [exact (eq_trans (evaluate_code_invariant _ _ _ _ E) ct)|].
pose proof (counter_effect_sound nvar body 0 K (dec_clock t) bound L) as A.
rewrite E,(proj1 WORD_ADD_0) in A; exact A. }
specialize (rule keep (fun t H => P (dec_clock t) (proj1 H)) s (conj C len) Logic.I).
rewrite (ordered_index_word _ _ _ _ start) in rule.
eapply N.le_trans; [exact rule|]. apply N.add_le_mono_r,N.mul_le_mono_l.
unfold visits,limit; rewrite N.div_1_r,N.add_0_r.
change (signed_index (n2w 0)) with (INT_MIN 64).
pose proof (signed_index_Z bound) as Z. unfold Zs in Z.
destruct (INT_MIN 64 <=? w2n bound); lia.
Qed.

Definition offsets := function_body guestFn_ssz_check_offsets.
Definition offsets_parts := match offsets with
| Seq prefix (Dec _ _ _ (Seq (While _ loop) tail)) => (prefix,loop,tail)
| _ => (panLang.Skip,panLang.Skip,panLang.Skip) end.
Definition offset_prefix := fst (fst offsets_parts).
Definition offset_step := snd (fst offsets_parts).
Definition offset_end := snd offsets_parts.

Theorem offsets_body_cost {F} (s : state 64 F) w :
code s = guest_table -> has_word s (strlit "n") w ->
clock s <= 3*w2n w+1 + clock (snd (evaluate (offsets,s))).
Proof.
intros C len. set (i := strlit "i"). set (n := strlit "n").
change offsets with (Seq offset_prefix (Dec i One (Const (n2w 0))
(Seq (While (Cmp Less (Var Local i) (Var Local n)) offset_step) offset_end))).
change (3*w2n w+1) with (0+(3*w2n w+1)).
apply seq_budget_at; [exact (source_cost_sound _ _ (eq_refl : source_cost offset_prefix = Some 0) s)|].
intros t E. assert (Ct := eq_trans (evaluate_code_invariant _ _ _ _ E) C).
pose proof (counter_effect_sound n offset_prefix 0 eq_refl s w len) as L.
rewrite E,(proj1 WORD_ADD_0) in L. cbn [effect_post] in L.
apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
set (entry := set_locals _ t). apply seq_budget_at.
- apply (signed_length_loop i n offset_step w 2); try reflexivity.
+ exact (startup_tree_sound 32 offset_step 2 eq_refl).
+ exact Ct.
+ unfold has_word,entry; cbn [locals set_locals]. rewrite FLOOKUP_UPDATE; exact L.
- intros u G. apply (startup_tree_sound 32 offset_end 1 eq_refl).
exact (eq_trans (evaluate_code_invariant _ _ _ _ G) Ct).
Qed.

Local Transparent guest_table guestAst.
Example offsets_lookup : FLOOKUP guest_table (strlit "ssz_check_offsets") =
Some ([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst offsets.

Lemma offsets_call_cost {F} (s : state 64 F) off len fixed total w :
code s = guest_table -> eval s len = Some (ValWord w) ->
clock s <= 2+3*w2n w + clock (snd (evaluate (discard "ssz_check_offsets" [off;len;fixed;total],s))).
Proof.
intros C L. replace (2+3*w2n w) with (1+(3*w2n w+1)) by lia.
apply call_argument_cost; [exact Logic.I|]. intros vs p ls sh args lookup.
cbn [extra.OPT_MMAP] in args. rewrite L in args.
destruct (eval s off) as [v|]; [|discriminate args].
destruct (eval s fixed) as [x|]; [|discriminate args].
destruct (eval s total) as [y|]; [|discriminate args]. injection args as <-.
unfold lookup_code in lookup. rewrite C,offsets_lookup in lookup.
destruct (_ && _)%bool; [|discriminate lookup]. injection lookup as <- <- <-. apply offsets_body_cost; [exact C|reflexivity].
Qed.

Definition offset_rule (p : prog 64) := match p with
| Call (Some (None,None)) f args => if decide (f=strlit "ssz_check_offsets") then
match args with [_;Const w;_;_] => Some (2+3*w2n w) | _ => None end else init_rule p
| _ => init_rule p end.
Lemma offset_rule_sound {F} p n : offset_rule p = Some n -> @guest_budget F p n.
Proof.
destruct p; try exact (@init_rule_sound F _ n). destruct o as [[[v|] [h|]]|]; try exact (@init_rule_sound F _ n).
cbn [offset_rule]. destruct (decide _) as [->|]; [|exact (@init_rule_sound F _ n)].
intro check. destruct l as [|off [|len rest]]; try discriminate check.
destruct len; try discriminate check. destruct rest as [|x [|y rest]]; try discriminate check.
destruct rest; [|discriminate check]. injection check as <-. intros s C.
exact (offsets_call_cost s off (Const w) x y w C eq_refl).
Qed.
Local Transparent guest_table.
Definition offset_tree := extended_tree_cost offset_rule guestAst.
Theorem offset_tree_sound {F} depth p n : offset_tree depth p = Some n -> @guest_budget F p n.
Proof. exact (extended_tree_cost_sound offset_rule guestAst (@offset_rule_sound F) depth p n). Qed.
Local Transparent guestAst.
Definition precheck_price := offset_tree 160 (function_body guestFn_precheck_host_ssz_header).

Example precheck_checked : precheck_price = Some 85.
Proof. vm_compute; reflexivity. Qed.
Example precheck_lookup : FLOOKUP guest_table (strlit "precheck_host_ssz_header") =
Some ([],(function_body guestFn_precheck_host_ssz_header,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst offset_tree function_body.
Lemma precheck_callee {F} : @callee_budget F (strlit "precheck_host_ssz_header") 85.
Proof.
apply (checked_callee _ _ _ _ _ precheck_lookup).
exact (offset_tree_sound 160 _ 85 precheck_checked).
Qed.

Lemma install_summary {F} (m : summary_map) f b :
@summaries_sound F m -> @callee_budget F f b -> @summaries_sound F (m |+ (f,b)).
Proof.
intros S B g n E. rewrite FLOOKUP_UPDATE in E. destruct (decide _) as [->|].
- injection E as <-; exact B.
- exact (S _ _ E).
Qed.
Definition prechecked_table := (guest_summaries 3) |+ (strlit "precheck_host_ssz_header",85).
Theorem prechecked_table_sound {F} : @summaries_sound F prechecked_table.
Proof. exact (install_summary _ _ _ (guest_summaries_checked 3) (@precheck_callee F)). Qed.
End Qzd.

Module Qze.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzd.
Local Opaque guest_table guestAst.


Definition blob := function_body guestFn_input_blob.
Definition copy_tail := match blob with Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ tail))) => tail | _ => panLang.Skip end.
Definition copy_step := match copy_tail with Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _)) => b | _ => panLang.Skip end.
Definition copy_ret := match copy_tail with Dec _ _ _ (Dec _ _ _ (Seq _ r)) => r | _ => panLang.Skip end.

Theorem copy_tail_cost {F} (s : state 64 F) len :
has_word s (strlit "len") len -> w2n len <= 1073741808 ->
clock s <= (w2n len+7)/8 + clock (snd (evaluate (copy_tail,s))).
Proof.
intros L cap. set (i := strlit "i"). set (n := strlit "len"). set (w := strlit "w").
change copy_tail with (Dec i One (Const (n2w 0)) (Dec w One (Const (n2w 0))
(Seq (While (Cmp Lower (Var Local i) (Var Local n)) copy_step) copy_ret))).
apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
set (entry := set_locals _ _). assert (I : has_word entry i (n2w 0)) by reflexivity ||
(unfold has_word,entry; cbn [locals set_locals]; rewrite !FLOOKUP_UPDATE; reflexivity).
assert (Nw : has_word entry n len).
{ unfold has_word,entry; cbn [locals set_locals]; rewrite !FLOOKUP_UPDATE; exact L. }
rewrite <- (N.add_0_r ((w2n len+7)/8)). apply seq_budget_at.
- pose proof (local_length_loop i n copy_step 8 len 0 eq_refl eq_refl eq_refl eq_refl
ltac:(change (w2n len+7 < 18446744073709551616); lia) entry Nw) as B.
rewrite (index_of_word _ _ _ I) in B. unfold visits in B.
change (w2n (n2w 0 : word 64)) with 0 in B. rewrite N.sub_0_r,N.mul_1_l in B. exact B.
- intros t E. exact (source_cost_sound copy_ret 0 eq_refl t).
Qed.

Local Transparent guest_table guestAst.
Example trap_decl : FLOOKUP guest_table (strlit "trap_with") =
Some ([(strlit "code",One)],(function_body guestFn_trap_with,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Lemma trap_stops {F} (s t : state 64 F) args :
code s = guest_table -> evaluate (discard "trap_with" args,s) <> (None,t).
Proof.
intros C E. unfold discard in E. rewrite evaluate_eqn in E. cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate E].
unfold lookup_code in E. rewrite C,trap_decl in E. destruct (_ && _)%bool; [|discriminate E].
destruct (clock s =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate (function_body guestFn_trap_with,_)) as [[r|] u] eqn:A; try discriminate E.
destruct r; try discriminate E.
match type of A with _ = (Some (panSem.Return ?v),_) =>
pose proof (returns_literal_sound (n2w 0) (function_body guestFn_trap_with) eq_refl _ _ v A) as Z;
pose proof (returns_literal_sound (n2w 1) (function_body guestFn_trap_with) eq_refl _ _ v A) as O;
rewrite Z in O; discriminate O end.
Qed.
Lemma binding_frame_budget {F} (s : state 64 F) keep w key shape f args tail m n :
@callee_budget F f m -> keep <> key -> has_word s keep w -> code s = guest_table ->
(forall t : state 64 F, code t = guest_table -> has_word t keep w -> clock t <= n+clock (snd (evaluate (tail,t)))) ->
clock s <= 1+m+n+clock (snd (evaluate (DecCall key shape f args tail,s))).
Proof.
intros callee diff word C cont. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|cbn [snd]; lia]. rewrite C.
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|cbn [snd]; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
rewrite fix_clock_evaluate. specialize (callee _ _ _ _ L (set_locals ls (dec_clock s)) C).
destruct (evaluate (p,_)) as [[r|] t] eqn:E;
cbn [snd clock set_locals dec_clock set_clock] in callee.
2: cbn [snd]; lia.
destruct r; try (cbn [clock snd set_locals empty_locals]; lia).
destruct (_ && _)%bool; [|cbn [snd]; lia].
match goal with |- context [evaluate (tail,?entry)] =>
assert (W : has_word entry keep w) by (unfold has_word; cbn [locals set_var set_locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence);
specialize (cont entry (eq_trans (evaluate_code_invariant _ _ _ _ E) C) W);
destruct (evaluate (tail,entry)) end.
cbn [snd clock set_var set_locals] in *; lia.
Qed.

Definition length_guard := match blob with Dec _ _ _ (Seq _ (Seq g _)) => g | _ => panLang.Skip end.
Definition blob_alloc := match blob with Dec _ _ _ (Seq _ (Seq _ a)) => a | _ => panLang.Skip end.
Lemma guard_fallthrough {F} (s t : state 64 F) :
code s = guest_table -> evaluate (length_guard,s) = (None,t) ->
exists w, has_word t (strlit "len") w /\ w2n w <= 1073741808.
Proof.
intros C E. change length_guard with (If (Cmp Lower (Const (n2w 1073741808)) (Var Local (strlit "len"))) (discard "trap_with" [Const (n2w 8)]) panLang.Skip) in E. rewrite evaluate_eqn in E. cbn [evaluate_body eval] in E.
destruct (FLOOKUP (locals s) (strlit "len")) as [[[len]|fs|nm fs]|] eqn:L; try discriminate E.
cbn [ValWord word_cmp] in E. rewrite word_lo_w2n in E.
change (w2n (n2w 1073741808 : word 64)) with 1073741808 in E.
destruct (N.ltb_spec 1073741808 (w2n len)) as [big|ok].
- exfalso. exact (trap_stops s t [Const (n2w 8)] C E).
- change (evaluate (panLang.Skip,s) = (None,t)) in E. rewrite evaluate_eqn in E.
injection E as <-. exists len; auto.
Qed.
Theorem input_blob_cost {F} : @guest_budget F blob 134217730.
Proof.
unfold blob. apply declaration_budget.
change (@guest_budget F (Seq (ShMemLoad OpW Local (strlit "len") (Const (n2w 1073741832)))
(Seq length_guard blob_alloc)) (0+134217730)). apply sequence_budget.
- intros s C. exact (source_cost_sound (ShMemLoad OpW Local (strlit "len") (Const (n2w 1073741832))) 0 eq_refl s).
- intros s C. change 134217730 with (1+134217729).
apply seq_budget_at.
+ exact (startup_tree_sound 32 length_guard 1 eq_refl s C).
+ intros t E. destruct (guard_fallthrough s t C E) as [len [L cap]].
change 134217729 with (1+2+134217726).
unfold blob_alloc. apply binding_frame_budget with (keep:=strlit "len") (w:=len).
* exact alloc_budget.
* discriminate.
* exact L.
* exact (eq_trans (evaluate_code_invariant _ _ _ _ E) C).
* intros u _ Lu. eapply N.le_trans; [exact (copy_tail_cost u len Lu cap)|].
apply N.add_le_mono_r. change 134217726 with ((1073741808+7)/8).
apply N.Div0.div_le_mono. lia.
Qed.

Local Transparent guest_table guestAst.
Example input_blob_decl : FLOOKUP guest_table (strlit "input_blob") =
Some ([],(blob,Comb [One;One])).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Theorem input_blob_callee {F} : @callee_budget F (strlit "input_blob") 134217730.
Proof. exact (checked_callee _ _ _ _ _ input_blob_decl input_blob_cost). Qed.
End Qze.

Module Qzf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qzc Qze.

Definition enters_loop {F} g (s : state 64 F) :=
match eval s g with
| Some (Val (Word w)) => negb (bool_decide (w=n2w 0)) && negb (clock s =? 0)
| _ => false end.
Definition repeats_loop (r : option (panSem.result 64)) :=
match r with None | Some panSem.Continue => true | _ => false end.

Inductive loop_work {F} (charge : prog 64 -> N) g b : state 64 F -> N -> Prop :=
| work_guard s : enters_loop g s = false -> loop_work charge g b s (charge (While g b))
| work_exit s r t k : enters_loop g s = true ->
evaluate (b,dec_clock s) = (r,t) -> block_run charge b (dec_clock s) = Some k ->
repeats_loop r = false -> loop_work charge g b s (charge (While g b)+k)
| work_next s r t k n : enters_loop g s = true ->
evaluate (b,dec_clock s) = (r,t) -> block_run charge b (dec_clock s) = Some k ->
repeats_loop r = true -> loop_work charge g b t n -> loop_work charge g b s (charge (While g b)+k+n).

Theorem loop_work_bound {F} charge g b price : block_bound charge b = Some price ->
forall s : state 64 F, let gc := charge (While g b) in
exists k, loop_work charge g b s k /\
k <= gc+(gc+price)*(clock s-clock (snd (evaluate (While g b,s)))).
Proof.
intros bound s. cbv zeta. remember (clock s) as ticks eqn:R. revert s R.
induction ticks as [ticks IH] using (well_founded_induction N.lt_wf_0).
intros s ->.
destruct (enters_loop g s) eqn:enter.
2: eexists; split; [apply work_guard; exact enter|nia].
pose proof enter as guard. unfold enters_loop in guard.
destruct (eval s g) as [[[w]|fs|nm fs]|] eqn:G; try discriminate guard.
apply Bool.andb_true_iff in guard as [take clk]. apply Bool.negb_true_iff in clk. apply N.eqb_neq in clk.
destruct (block_bound_sound _ _ _ bound (dec_clock s)) as [k [K small]].
destruct (evaluate (b,dec_clock s)) as [r t] eqn:E.
pose proof (evaluate_clock _ _ _ _ E) as B. cbn [clock dec_clock set_clock] in B.
assert (step : clock t < clock s) by lia.
assert (unroll : evaluate (While g b,s) =
match r with None | Some panSem.Continue => evaluate (While g b,t)
| Some panSem.Break => (None,t) | _ => (r,t) end).
{ rewrite (evaluate_eqn (While g b)); cbn [evaluate_body]. rewrite G,take.
apply N.eqb_neq in clk. rewrite clk,fix_clock_evaluate,E. reflexivity. }
destruct (repeats_loop r) eqn:repeat.
- destruct (IH (clock t) step t eq_refl) as [n [work N]].
eexists; split; [eapply work_next; eassumption|]. rewrite unroll.
assert (final_le : clock (snd (evaluate (While g b,t))) <= clock t).
{ destruct (evaluate (While g b,t)) as [o u] eqn:ev. exact (evaluate_clock _ _ _ _ ev). }
destruct r as [res|]; [destruct res|]; try discriminate repeat; cbn [snd]; nia.
- eexists; split; [eapply work_exit; eassumption|]. rewrite unroll.
destruct r as [res|]; [destruct res|]; try discriminate repeat; cbn [snd]; nia.
Qed.




Definition copy_guard : exp 64 := Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "len")).
End Qzf.

Module Qz10.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Section Run.
Context {F : Type}.
Variable charge : prog 64 -> N.
Definition subrun := prog 64 -> state 64 F -> option N.

(** Both kinds of call enter the callee with a fresh local environment.
    The continuation sees its result and the caller's locals. *)
Definition call_work (lower : subrun) (s : state 64 F) name args
(after_call : shape -> option (result 64) -> state 64 F -> option N) :=
match OPT_MMAP (eval s) args with
| Some vs => match lookup_code (code s) name vs with
| Some (body,(ls,sh)) =>
if clock s =? 0 then Some 0 else
let entry := set_locals ls (dec_clock s) in
let '(r,t) := evaluate (body,entry) in
sum_grades (lower body entry) (after_call sh r t)
| None => Some 0 end
| None => Some 0 end.

Fixpoint work_layer (lower : subrun) (p : prog 64) (s : state 64 F) {struct p} : option N :=
prefix_grade (charge p) (
match p with
| Dec x sh e b => match eval s e with
| Some v => if bool_decide (sh=shape_of v) then work_layer lower b (set_locals (locals s |+ (x,v)) s) else Some 0
| None => Some 0 end
| Seq l r => match evaluate (l,s) with
| (None,t) => sum_grades (work_layer lower l s) (work_layer lower r t)
| _ => work_layer lower l s end
| If e l r => match eval s e with
| Some (Val (Word w)) => if negb (bool_decide (w=n2w 0)) then work_layer lower l s else work_layer lower r s
| _ => Some 0 end
| While e b => if enters_loop e s then
let t := dec_clock s in let '(r,u) := evaluate (b,t) in
sum_grades (work_layer lower b t) (if repeats_loop r then lower p u else Some 0)
else Some 0
| Call kind name args => call_work lower s name args (fun _ r t =>
match r,kind with
| Some (Exception eid exn), Some (_,Some (tag,(v,h))) =>
if bool_decide (eid=tag) then match FLOOKUP (eshapes s) eid with
| Some sh => if bool_decide (shape_of exn=sh) && is_valid_value s Local v exn
then lower h (set_var v exn (set_locals (locals s) t)) else Some 0
| None => Some 0 end else Some 0
| _,_ => Some 0 end)
| DecCall v sh name args q => call_work lower s name args (fun ret r t =>
match r with
| Some (panSem.Return val) => if bool_decide (shape_of val=sh) && bool_decide (shape_of val=ret)
then lower q (set_var v val (set_locals (locals s) t)) else Some 0
| _ => Some 0 end)
| _ => Some 0 end).

Fixpoint work_at (depth : nat) : subrun :=
match depth with
| O => work_layer (fun _ _ => None)
| Datatypes.S n => work_layer (work_at n)
end.
Definition source_work p (s : state 64 F) := work_at (N.to_nat (clock s)) p s.
Definition priced (x : option N) := exists n, x=Some n.
Lemma priced_prefix n x : priced x -> priced (prefix_grade n x).
Proof. intros [k ->]; eexists; reflexivity. Qed.
Lemma priced_sum x y : priced x -> priced y -> priced (sum_grades x y).
Proof. intros [k ->] [j ->]; eexists; reflexivity. Qed.

Lemma call_work_total lower s name args after_call cap :
clock s <= cap ->
(forall p t, clock t < cap -> priced (lower p t)) ->
(forall sh r t, clock t < cap -> priced (after_call sh r t)) ->
priced (call_work lower s name args after_call).
Proof.
intros cap_ok sub k. unfold call_work.
destruct (OPT_MMAP _ _) as [vs|]; [|eexists; reflexivity].
destruct (lookup_code _ _ _) as [[p [ls sh]]|]; [|eexists; reflexivity].
destruct (clock s =? 0) eqn:C; [eexists; reflexivity|].
apply N.eqb_neq in C. set (entry:=set_locals ls (dec_clock s)).
assert (less : clock entry < cap) by (change (clock s-1 < cap); lia).
destruct (evaluate (p,entry)) as [r t] eqn:E. apply priced_sum; [apply sub,less|].
apply k. pose proof (evaluate_clock _ _ _ _ E); lia.
Qed.

Lemma work_layer_total cap lower :
(forall p t, clock t < cap -> priced (lower p t)) ->
forall p st, clock st <= cap -> priced (work_layer lower p st).
Proof.
intros rec p. induction p; intros st lim; cbn [work_layer]; apply priced_prefix;
try solve [eexists; reflexivity].
- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try (eexists; reflexivity).
apply IHp,lim.
- destruct (evaluate (p1,st)) as [[r|] t] eqn:E; [apply IHp1,lim|].
apply priced_sum; [apply IHp1,lim|apply IHp2]. pose proof (evaluate_clock _ _ _ _ E); lia.
- destruct (eval st e) as [[[w]|fs|name fs]|]; try (eexists; reflexivity).
destruct (negb _); auto.
- destruct (enters_loop e st) eqn:G; [|eexists; reflexivity].
unfold enters_loop in G. destruct (eval st e) as [[[w]|fs|name fs]|]; try discriminate.
apply Bool.andb_true_iff in G as [_ C]. apply Bool.negb_true_iff,N.eqb_neq in C.
destruct (evaluate (p,dec_clock st)) as [r t] eqn:E. apply priced_sum.
+ apply IHp. change (clock st-1<=cap); lia.
+ destruct (repeats_loop r); [apply rec|eexists; reflexivity].
pose proof (evaluate_clock _ _ _ _ E) as L. change (clock t<=clock st-1) in L; lia.
- apply (call_work_total _ _ _ _ _ cap); auto.
intros sh r t small. destruct r as [[]|]; try (destruct o as [[rt [[tag [var h]]|]]|]); try (eexists; reflexivity).
repeat match goal with |- context [if ?b then _ else _] => destruct b end;
repeat match goal with |- context [FLOOKUP ?m ?k] => destruct (FLOOKUP m k) end;
repeat match goal with |- context [if ?b then _ else _] => destruct b end;
first [eexists; reflexivity | apply rec,small].
- apply (call_work_total _ _ _ _ _ cap); auto.
intros sh r t small. destruct r as [[]|]; try (eexists; reflexivity).
destruct (andb _ _); [apply rec,small|eexists; reflexivity].
Qed.

Theorem work_at_total depth p s :
(N.to_nat (clock s)<=depth)%nat -> priced (work_at depth p s).
Proof.
revert p s. induction depth as [|depth IH]; intros p s enough; cbn [work_at].
- apply (work_layer_total 0); [intros; lia|lia].
- apply (work_layer_total (N.of_nat (S depth))); [intros; apply IH; lia|lia].
Qed.
Theorem source_work_total p s : exists k, source_work p s=Some k.
Proof. apply work_at_total; lia. Qed.

Lemma work_layer_block lower p s k :
block_run charge p s=Some k -> work_layer lower p s=Some k.
Proof.
revert s k. induction p; intros st k H; cbn [block_run work_layer] in *;
try discriminate; try exact H.
- destruct (eval st e) as [v|]; [destruct (bool_decide _)|]; try exact H.
destruct (block_run charge p _) eqn:B; [rewrite (IHp _ _ B); exact H|discriminate].
- destruct (evaluate (p1,st)) as [[r|] t];
destruct (block_run charge p1 st) eqn:A; try discriminate; rewrite (IHp1 _ _ A); try exact H.
destruct (block_run charge p2 t) eqn:B; [rewrite (IHp2 _ _ B); exact H|discriminate].
- destruct (eval st e) as [[[w]|fs|name fs]|]; try exact H. destruct (negb _);
match type of H with context [block_run charge ?q ?t] =>
destruct (block_run charge q t) eqn:B; [|discriminate];
match goal with IH : forall _ _, block_run charge q _ = _ -> _ |- _ =>
rewrite (IH _ _ B); exact H end end.
Qed.

Theorem source_work_block p s k :
block_run charge p s=Some k -> source_work p s=Some k.
Proof. unfold source_work; destruct (N.to_nat (clock s)); apply work_layer_block. Qed.

Theorem work_at_loop g b s k : loop_work charge g b s k ->
forall depth, (N.to_nat (clock s)<=depth)%nat -> work_at depth (While g b) s=Some k.
Proof.
intro W. induction W; intros depth enough.
- destruct depth; cbn [work_at work_layer]; rewrite H; unfold prefix_grade; cbn [option_map]; now rewrite N.add_0_r.
- destruct depth; cbn [work_at work_layer]; rewrite H,H0,H2;
rewrite (work_layer_block _ _ _ _ H1); unfold sum_grades,prefix_grade; cbn; now rewrite N.add_0_r.
- assert (less:clock t < clock s).
{ pose proof (evaluate_clock _ _ _ _ H0) as L. change (clock t<=clock s-1) in L.
unfold enters_loop in H. destruct (eval s g) as [[[w]|fs|name fs]|]; try discriminate.
apply Bool.andb_true_iff in H as [_ C]. apply Bool.negb_true_iff,N.eqb_neq in C; lia. }
destruct depth as [|d]; [lia|]. cbn [work_at work_layer]; rewrite H,H0,H2.
rewrite (work_layer_block _ _ _ _ H1), (IHW d ltac:(lia)).
unfold sum_grades,prefix_grade; cbn; f_equal; lia.
Qed.

Theorem source_work_loop g b s k : loop_work charge g b s k ->
source_work (While g b) s=Some k.
Proof. intros W; apply work_at_loop; [exact W|lia]. Qed.
End Run.
End Qz10.

Module Qz11.
Import Base.
Import words.
Import list.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qzc Qzf.
Open Scope N_scope.

Import option.
Import extra.
Import Qz10.
Section Equations.
Context {F : Type}.
Variable charge : prog 64 -> N.
Definition extends (x y : option N) := forall n, x=Some n -> y=Some n.
Lemma extends_refl x : extends x x.
Proof. firstorder. Qed.
Lemma extends_prefix a x y : extends x y -> extends (prefix_grade a x) (prefix_grade a y).
Proof. intros R n H; destruct x; [rewrite (R _ eq_refl); exact H|discriminate]. Qed.
Lemma extends_sum x y u v : extends x u -> extends y v -> extends (sum_grades x y) (sum_grades u v).
Proof. intros L R n H; destruct x,y; try discriminate; rewrite (L _ eq_refl),(R _ eq_refl);exact H. Qed.

Lemma call_work_extends (a b : @subrun F) s name args k h :
(forall p t, extends (a p t) (b p t)) ->
(forall sh r t, extends (k sh r t) (h sh r t)) ->
extends (call_work a s name args k) (call_work b s name args h).
Proof.
intros A K. unfold call_work. destruct (OPT_MMAP _ _); [|apply extends_refl].
destruct (lookup_code _ _ _) as [[p [ls sh]]|]; [|apply extends_refl].
destruct (clock s =? 0); [apply extends_refl|]. destruct (evaluate _) as [r t].
now apply extends_sum.
Qed.
Lemma work_layer_extends (a b : @subrun F) :
(forall p t, extends (a p t) (b p t)) ->
forall p t, extends (work_layer charge a p t) (work_layer charge b p t).
Proof.
intros rec p. induction p; intro st; cbn [work_layer]; apply extends_prefix; try apply extends_refl.
- destruct (eval st e); [destruct (bool_decide _)|]; auto using extends_refl.
- destruct (evaluate (p1,st)) as [[r|] t]; auto using extends_sum.
- destruct (eval st e) as [[[w]|fs|name fs]|]; try apply extends_refl.
destruct (negb _); auto.
- destruct (enters_loop e st); [|apply extends_refl]. destruct (evaluate _) as [r t].
apply extends_sum; auto. destruct (repeats_loop r); auto using extends_refl.
- apply call_work_extends; auto. intros sh r t. destruct r as [[]|]; try (destruct o as [[rt [[tag [var h]]|]]|]); try apply extends_refl.
repeat match goal with |- context [if ?b then _ else _] => destruct b end;
repeat match goal with |- context [FLOOKUP ?m ?k] => destruct (FLOOKUP m k) end;
repeat match goal with |- context [if ?b then _ else _] => destruct b end; auto using extends_refl.
- apply call_work_extends; auto. intros sh r t. destruct r as [[]|]; try apply extends_refl.
destruct (andb _ _); auto using extends_refl.
Qed.

Lemma work_deeper d : forall p (s : state 64 F),
extends (work_at charge d p s) (work_at charge (S d) p s).
Proof.
induction d; intros; apply work_layer_extends; [intros q t n H; discriminate|exact IHd].
Qed.

Lemma work_depth_mono d e : (d<=e)%nat -> forall p (s : state 64 F),
extends (work_at charge d p s) (work_at charge e p s).
Proof.
intro L. induction L; intros p s; [apply extends_refl|].
intros k H. apply work_deeper, IHL,H.
Qed.

Lemma work_at_canonical d p (s : state 64 F) :
extends (work_at charge d p s) (source_work charge p s).
Proof.
unfold source_work. destruct (Nat.le_ge_cases d (N.to_nat (clock s))) as [L|L].
- apply work_depth_mono,L.
- destruct (source_work_total charge p s) as [k K]. unfold source_work in K.
intros j J. pose proof (work_depth_mono _ _ L p s k K); congruence.
Qed.

Theorem source_work_unfold p (s : state 64 F) :
source_work charge p s = work_layer charge (source_work charge) p s.
Proof.
destruct (source_work_total charge p s) as [k K]. rewrite K.
symmetry. unfold source_work in K. destruct (N.to_nat (clock s)) as [|d].
- eapply (work_layer_extends (fun _ _=>None)); [intros q t n H; discriminate|exact K].
- eapply (work_layer_extends (work_at charge d)); [apply work_at_canonical|exact K].
Qed.
End Equations.
End Qz11.

Module Qz12.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Definition arena_rank (address : word 64) stride :=
(heapEnd - N.max sourceBase (w2n address) + (stride-1))/stride.

Lemma ordinary_cell w : ordinaryDomain w ->
sourceBase <= w2n w /\ w2n w+8 <= heapEnd.
Proof.
unfold ordinaryDomain. intros H. apply pan_globalsProof.in_addresses in H as [i [E B]].
change (i < 3888119741) in B. change (w = (n2w sourceBase+n2w i*n2w 8)%w) in E.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change (2701131776 <= (2701131776+i*8) mod 18446744073709551616 /\
(2701131776+i*8) mod 18446744073709551616+8 <= 33806089704).
rewrite N.mod_small by lia; lia.
Qed.
Lemma ordinary_byte w : ordinaryDomain (byte_align w) -> sourceBase <= w2n w < heapEnd.
Proof.
intro D. destruct (ordinary_cell _ D) as [lo hi].
unfold byte_align in lo,hi; rewrite w2n_align in lo,hi.
change (sourceBase <= (w2n w/8)*8) in lo. change ((w2n w/8)*8+8 <= heapEnd) in hi.
lia.
Qed.
Lemma arena_rank_decreases w stride :
0 < stride <= 32 -> sourceBase <= w2n w < heapEnd ->
arena_rank (w+n2w stride)%w stride < arena_rank w stride.
Proof.
intros range inside. unfold arena_rank,word_add. rewrite !w2n_n2w.
change (dimword 64) with 18446744073709551616.
assert (fit : w2n w+stride < 18446744073709551616) by (unfold heapEnd,stackStart,globalsWords,ramEnd,ramStart,ramSize,stackSize in *; lia).
rewrite (N.mod_small stride) by lia. rewrite N.mod_small by lia.
rewrite !N.max_r by lia.
destruct (N.leb_spec (w2n w+stride) heapEnd).
- replace (heapEnd-w2n w+(stride-1)) with ((heapEnd-(w2n w+stride)+(stride-1))+1*stride) by lia.
rewrite N.div_add by lia. lia.
- replace (heapEnd-(w2n w+stride)) with 0 by lia. rewrite N.add_0_l,N.div_small by lia.
apply N.div_str_pos; lia.
Qed.

Definition dst_index := Op Add [local_arg "dst";local_arg "i"].
Definition scalar_store_value (e : exp 64) :=
match e with Const _ | panLang.Load One _ => true | _ => false end.
Lemma scalar_flatten {F} e (s : state 64 F) v :
scalar_store_value e = true -> eval s e = Some v -> exists a rest, flatten v = a::rest.
Proof.
destruct e; intro H; try discriminate H.
- cbn [eval]; intros [= <-]; repeat eexists.
- destruct s0; try discriminate H. cbn [eval is_wf_shape].
destruct (eval s e) as [[[addr]|fs|nm fs]|]; try discriminate.
unfold mem_load. cbn [mem_load_f]. destruct (classical_dec _); try discriminate.
intros [= <-]; repeat eexists.
Qed.

Definition is_dst_index (e : exp 64) := match e with
| Op Add [Var Local dst;Var Local i] => bool_decide (dst=strlit "dst") && bool_decide (i=strlit "i")
| _ => false end.
Lemma dst_index_shape e : is_dst_index e = true -> e = dst_index.
Proof.
destruct e; try discriminate. destruct b; try discriminate.
destruct l as [|x xs]; [discriminate|]. destruct x; try discriminate. destruct v; try discriminate.
destruct xs as [|y ys]; [discriminate|]. destruct y; try discriminate. destruct v; try discriminate.
destruct ys; [|discriminate]. cbn [is_dst_index]. rewrite Bool.andb_true_iff. intros [X Y]; apply (proj1 (bool_decide_spec _)) in X,Y.
subst; reflexivity.
Qed.
Definition writes_first (p : prog 64) :=
match p with
| Seq (Store a v) _ => is_dst_index a && scalar_store_value v
| Seq (StoreByte a _) _ => is_dst_index a
| _ => false end.

Lemma first_store_address {F} p (s t : state 64 F) :
writes_first p = true -> memaddrs s = ordinaryDomain -> evaluate (p,s) = (None,t) ->
exists w, eval s dst_index = Some (ValWord w) /\ sourceBase <= w2n w < heapEnd.
Proof.
destruct p; intro check; try discriminate check. intros domain E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
destruct (evaluate (p1,s)) as [[r|] u] eqn:P; [discriminate E|].
destruct p1; try discriminate check.
- cbn [writes_first] in check. apply Bool.andb_true_iff in check as [A V].
apply dst_index_shape in A; subst.
rewrite evaluate_eqn in P; cbn [evaluate_body] in P.
destruct (eval s dst_index) as [[[addr]|fs|nm fs]|] eqn:D; try discriminate P.
destruct (eval s e0) as [v|] eqn:S; [|discriminate P].
destruct (scalar_flatten _ _ _ V S) as [v0 [xs Flat]]. rewrite Flat in P.
cbn [mem_stores] in P. unfold mem_store in P.
destruct (classical_dec _) as [ok|]; [|discriminate P]. rewrite domain in ok.
exists addr; split; [reflexivity|destruct (ordinary_cell _ ok); lia].
- cbn [writes_first] in check. apply dst_index_shape in check; subst.
rewrite evaluate_eqn in P; cbn [evaluate_body] in P.
destruct (eval s dst_index) as [[[addr]|fs|nm fs]|] eqn:D; try discriminate P.
destruct (eval s e0) as [[[w]|fs|nm fs]|]; try discriminate P.
unfold mem_store_byte in P. destruct (memory s (byte_align addr)); try discriminate P.
destruct (classical_dec _) as [ok|]; [|discriminate P].
exists addr; split; [reflexivity|apply ordinary_byte; now rewrite <- domain].
Qed.

Definition address_rank {F} (s : state 64 F) d :=
match eval s dst_index with Some (Val (Word w)) => arena_rank w d | _ => 0 end.
Lemma dst_index_value {F} (s : state 64 F) base idx :
has_word s (strlit "dst") base -> has_word s (strlit "i") idx ->
eval s dst_index = Some (ValWord (base+idx)%w).
Proof.
intros D I. cbn [dst_index local_arg eval extra.OPT_MMAP]. rewrite D,I.
change (Some (ValWord (base+(idx+n2w 0))%w) = Some (ValWord (base+idx)%w)). now rewrite (proj1 WORD_ADD_0).
Qed.

Lemma address_progress {F} p d (s t : state 64 F) :
writes_first p = true -> counter_effect (strlit "dst") p = Some 0 ->
counter_effect (strlit "i") p = Some d -> 0 < d <= 32 ->
memaddrs s = ordinaryDomain -> evaluate (p,s) = (None,t) ->
address_rank t d < address_rank s d.
Proof.
intros head frame step small D E.
destruct (first_store_address p s t head D E) as [addr [A ok]].
assert (words : exists base idx, has_word s (strlit "dst") base /\ has_word s (strlit "i") idx).
{ cbn [dst_index local_arg eval extra.OPT_MMAP] in A.
destruct (FLOOKUP (locals s) (strlit "dst")) as [[[base]|fs|nm fs]|] eqn:B;
destruct (FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I;
try discriminate A; try solve [exists base,idx; split; assumption]. }
destruct words as [base [idx [B I]]]. pose proof (dst_index_value _ _ _ B I) as Bidx.
rewrite Bidx in A; injection A as <-. pose proof (counter_effect_sound _ _ _ frame s base B) as K.
pose proof (counter_effect_sound _ _ _ step s idx I) as S. rewrite E,(proj1 WORD_ADD_0) in K; rewrite E in S.
unfold address_rank; rewrite Bidx,(dst_index_value _ _ _ K S).
rewrite WORD_ADD_ASSOC. apply arena_rank_decreases; assumption.
Qed.

Definition scan_checks p d :=
writes_first p = true /\ counter_effect (strlit "dst") p = Some 0 /\
counter_effect (strlit "i") p = Some d /\ store_body p = true /\ source_cost p = Some 0.

Lemma store_body_continue {F} body (s : state 64 F) t : store_body body = true ->
evaluate (body,s) <> (Some panSem.Continue,t).
Proof.
revert s t. induction body; intros start final C; try discriminate C;
rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
all: try solve [repeat match goal with |- context [match ?e with _ => _ end] => destruct e end; discriminate].
apply Bool.andb_true_iff in C as [P Q].
destruct (evaluate (body1,start)) as [[r|] mid] eqn:E; [intro eq; injection eq as -> ->; exact (IHbody1 _ _ P E)|apply IHbody2; exact Q].
Qed.
Lemma bounded_store_loop {F} g b d : scan_checks b d -> 0<d<=32 ->
forall s : state 64 F, memaddrs s = ordinaryDomain ->
clock s <= 1+address_rank s d + clock (snd (evaluate (While g b,s))).
Proof.
intros [head [frame [delta [stores zero]]]] small s.
remember (address_rank s d) as rank eqn:R. revert s R.
induction rank as [rank IH] using (well_founded_induction N.lt_wf_0).
intros s -> D. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval s g) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock s =? 0) eqn:clk; [apply N.eqb_eq in clk; lia|].
apply N.eqb_neq in clk.
pose proof (source_cost_sound _ _ zero (dec_clock s)) as B.
destruct (evaluate (b,dec_clock s)) as [[r|] t] eqn:E; cbn [clock dec_clock set_clock snd] in B.
- destruct r; try (cbn [snd]; lia). exfalso; exact (store_body_continue _ _ _ stores E).
- pose proof (address_progress b d (dec_clock s) t head frame delta small D E) as lt.
assert (same : address_rank (dec_clock s) d = address_rank s d) by reflexivity.
rewrite same in lt. pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as domain.
specialize (IH _ lt t eq_refl (eq_trans domain D)). lia.
Qed.

Definition window_budget d := 1+(heapEnd-sourceBase+(d-1))/d.
Lemma scan_window {F} g b d : scan_checks b d -> 0<d<=32 ->
forall s : state 64 F, memaddrs s = ordinaryDomain ->
clock s <= window_budget d+clock (snd (evaluate (While g b,s))).
Proof.
intros checks small s D. eapply N.le_trans; [exact (bounded_store_loop g b d checks small s D)|].
apply N.add_le_mono_r. unfold window_budget. apply N.add_le_mono_l. unfold address_rank.
destruct (eval s dst_index) as [[[addr]|fs|nm fs]|]; try lia. unfold arena_rank.
apply N.Div0.div_le_mono; lia.
Qed.

Definition arena_budget {F} p n := forall s : state 64 F, memaddrs s = ordinaryDomain ->
clock s <= n+clock (snd (evaluate (p,s))).
Lemma arena_seq {F} p q m n : @arena_budget F p m -> @arena_budget F q n ->
@arena_budget F (Seq p q) (m+n).
Proof. intros P Q s D. apply seq_budget_at; [exact (P _ D)|].
intros t E. apply Q. exact (eq_trans (proj1 (evaluate_invariants _ _ _ _ E)) D).
Qed.
Lemma arena_optional {F} g p n : @arena_budget F p n -> @arena_budget F (If g p panLang.Skip) n.
Proof. intros P s D. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s g) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [exact (P _ D)|]. rewrite evaluate_eqn; cbn [evaluate_body snd]; lia.
Qed.
Definition arena_checked d := match recover_scan d with None => False | Some parts =>
function_body d = scan_program (strlit "i") (strlit "n") parts /\
scan_checks (wide_block parts) 32 /\ scan_checks (word_block parts) 8 /\
scan_checks (byte_block parts) 8 /\ scan_checks (last_byte parts) 1 end.
Example checked_memory_routines : arena_checked guestFn_memcpy /\ arena_checked guestFn_memzero.
Proof. vm_compute; repeat split; reflexivity. Qed.
Theorem guest_memory_budget {F} d : arena_checked d ->
@arena_budget F (function_body d) 39853227350.
Proof.
unfold arena_checked. destruct (recover_scan d) as [parts|]; [|contradiction].
intros [-> [wide [word [bytes last]]]] s D. unfold scan_program.
apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
set (entry := set_locals _ s).
change 39853227350 with ((window_budget 32+window_budget 8)+(window_budget 8+(window_budget 1+0))).
apply arena_seq; [apply arena_optional,arena_seq|unfold scan_suffix; apply arena_seq|exact D].
- exact (scan_window _ _ _ wide ltac:(lia)).
- exact (scan_window _ _ _ word ltac:(lia)).
- exact (scan_window _ _ _ bytes ltac:(lia)).
- apply arena_seq; [exact (scan_window _ _ _ last ltac:(lia))|].
intros t _. exact (source_cost_sound (panLang.Return _) 0 eq_refl t).
Qed.
End Qz12.

Module Qz13.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.



Definition subtract_one i := Assign Local i (Op Sub [Var Local i; Const (n2w 1)]) : prog 64.
Lemma countdown_step {F} i rest (s : state 64 F) w :
has_word s i w -> counter_effect i rest = Some 0 ->
let '(r,t) := evaluate (Seq (subtract_one i) rest,s) in effect_post i (w-n2w 1)%w r t.
Proof.
intros V K. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (subtract_one i)). cbn [subtract_one evaluate_body].
assert (A : eval s (Op Sub [Var Local i;Const (n2w 1)]) = Some (ValWord (w-n2w 1)%w)).
{ cbn [eval extra.OPT_MMAP]. rewrite V. reflexivity. }
rewrite A.
destruct (is_valid_value s Local i (ValWord (w-n2w 1)%w)) eqn:valid; [|exact Logic.I].
match goal with |- context [evaluate (rest,?entry)] =>
assert (D : has_word entry i (w-n2w 1)%w) by (unfold has_word; cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE; destruct (decide _); congruence);
pose proof (counter_effect_sound i rest 0 K entry (w-n2w 1)%w D) as T;
destruct (evaluate (rest,entry)); rewrite (proj1 WORD_ADD_0) in T; exact T end.
Qed.

Definition countdown_guard i := Cmp Less (Const (n2w 0)) (Var Local i) : exp 64.
Theorem countdown_cost {F} i rest ticks (K : counter_effect i rest = Some 0)
(cost : source_cost (Seq (subtract_one i) rest) = Some ticks) :
forall (s : state 64 F) w, has_word s i w ->
clock s <= (1+ticks)*w2n w +
clock (snd (evaluate (While (countdown_guard i) (Seq (subtract_one i) rest),s))).
Proof.
intros s w. remember (w2n w) as k eqn:R. revert s w R.
induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s w -> W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
cbn [countdown_guard eval]. rewrite W. cbn [ValWord word_cmp]. rewrite word_lt_Zs.
destruct (Z.ltb_spec (Zs (n2w 0 : word 64)) (Zs w)) as [pos|neg]; [change (negb (bool_decide ((n2w 1 : word 64) = n2w 0))) with true|change (negb (bool_decide ((n2w 0 : word 64) = n2w 0))) with false; cbn [snd]; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
assert (nz : 0 < w2n w).
{ change (0 < Zs w)%Z in pos. unfold Zs in pos. destruct (_ <=? _); lia. }
assert (pred : w2n (w-n2w 1)%w = w2n w-1).
{ rewrite word_sub_w2n; [reflexivity|rewrite word_ls_w2n; change ((1 <=? w2n w) = true); apply N.leb_le; lia]. }
pose proof (countdown_step i rest (dec_clock s) w W K) as step.
pose proof (source_cost_sound _ _ cost (dec_clock s)) as B.
destruct (evaluate (Seq (subtract_one i) rest, dec_clock s)) as [[r|] t] eqn:E.
- destruct r; cbn [effect_post clock dec_clock set_clock snd] in *; try contradiction; nia.
- specialize (IH (w2n (w-n2w 1)%w) ltac:(rewrite pred; lia) t (w-n2w 1)%w eq_refl step).
cbn [clock dec_clock set_clock snd] in *; rewrite pred in IH; nia.
Qed.

Definition div_body := function_body guestFn_udivmod.
Definition div_parts := match div_body with Seq a (Seq b (Dec _ _ _ (Dec _ _ _
(Dec _ _ _ (Seq (While _ (Seq _ rest)) ret))))) => (a,b,rest,ret)
| _ => (panLang.Skip,panLang.Skip,panLang.Skip,panLang.Skip) end.
Definition div_zero_check := fst (fst (fst div_parts)).
Definition div_small_check := snd (fst (fst div_parts)).
Definition div_step := snd (fst div_parts).
Definition div_result := snd div_parts.

Theorem div_body_cost {F} : @guest_budget F div_body 65.
Proof.
set (i := strlit "i").
change div_body with (Seq div_zero_check (Seq div_small_check
(Dec (strlit "q") One (Const (n2w 0)) (Dec (strlit "r") One (Const (n2w 0))
(Dec i One (Const (n2w 64)) (Seq (While (countdown_guard i)
(Seq (subtract_one i) div_step)) div_result)))))).
change 65 with (1+(0+64)). apply sequence_budget; [exact (startup_tree_sound 32 div_zero_check 1 eq_refl)|].
apply sequence_budget; [exact (startup_tree_sound 32 div_small_check 0 eq_refl)|].
apply declaration_budget,declaration_budget. intros s C. apply dec_word_budget with (w:=n2w 64); [reflexivity|].
cbv zeta. set (entry := set_locals _ s). apply (seq_budget_at _ _ entry 64 0).
- exact (countdown_cost i div_step 0 eq_refl eq_refl entry (n2w 64)
ltac:(unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity)).
- intros t _. exact (source_cost_sound div_result 0 eq_refl t).
Qed.
Local Transparent guest_table guestAst.
Example div_decl : FLOOKUP guest_table (strlit "udivmod") =
Some ([(strlit "a",One);(strlit "b",One)],(div_body,Comb [One;One])).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Theorem udivmod_cost {F} : @callee_budget F (strlit "udivmod") 65.
Proof. exact (checked_callee _ _ _ _ _ div_decl div_body_cost). Qed.
End Qz13.

Module Qz14.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.


Import Qze.

Definition unary_decl f d := FLOOKUP guest_table (strlit f) =
Some ([(strlit "si",One)],(function_body d,One)).
Local Transparent guestAst guest_table.
Example wrapper_declarations :
unary_decl "attempt_l1" guestFn_attempt_l1 /\
unary_decl "attempt_l2" guestFn_attempt_l2 /\
unary_decl "attempt_l3" guestFn_attempt_l3 /\
unary_decl "attempt_l4" guestFn_attempt_l4 /\
unary_decl "attempt_l5" guestFn_attempt_l5 /\
unary_decl "attempt_l6" guestFn_attempt_l6 /\
unary_decl "attempt_l7" guestFn_attempt_l7 /\
unary_decl "verify_stateless_new_payload" guestFn_verify_stateless_new_payload.
Proof. vm_compute; repeat split; reflexivity. Qed.
Local Opaque guestAst guest_table.
Lemma free_body {F} p : source_cost p = Some 0 -> @guest_budget F p 0.
Proof. intros E s _. exact (source_cost_sound _ _ E s). Qed.

Lemma wrapper_cost {F} g h p n :
@callee_budget F g n ->
(exists key sh e prefix tail dest tag slot args,
p = Dec key sh e (Seq (Call (Some (dest,Some (tag,(slot,prefix)))) g args) tail) /\
source_cost prefix = Some 0 /\ source_cost tail = Some 0) ->
unary_decl h (Function {| name := strlit h; inline := false; export := false;
params := [(strlit "si",One)]; body := p; fun_decl_return := One |}) ->
@callee_budget F (strlit h) (1+n).
Proof.
intros cost (k & sh & e & handler & tail & dest & tag & slot & args & -> & H & T) decl.
eapply checked_callee; [exact decl|]. replace (1+n) with ((1+n+0)+0) by lia.
apply declaration_budget,sequence_budget; [apply caught_budget; [exact cost|apply free_body; exact H]|apply free_body; exact T].
Qed.



Local Transparent guest_table guestAst.


Local Opaque guest_table guestAst.
End Qz14.

Module Qz15.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.


Import Qz13 Qze Qzb Qzd.
Definition decode_seed := prechecked_table |+ (strlit "udivmod",65) |+ (strlit "input_blob",134217730).
Lemma decode_seed_sound {F} : @summaries_sound F decode_seed.
Proof. apply install_summary; [apply install_summary; [exact prechecked_table_sound|exact udivmod_cost]|exact input_blob_callee]. Qed.
Definition decode_table := summary_pass (summary_pass decode_seed guestAst) guestAst.
Theorem decode_table_sound {F} : @summaries_sound F decode_table.
Proof. apply summary_pass_sound,summary_pass_sound,decode_seed_sound. Qed.





Import Qz14.
End Qz15.

Module Qz16.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.



Definition log_parts := match function_body guestFn_ceil_log2 with
| Dec _ _ _ (Seq (While g b) r) => (g,b,r) | _ => (Const (n2w 0),panLang.Skip,panLang.Skip) end.
Definition log_guard := fst (fst log_parts).
Definition log_step := snd (fst log_parts).
Definition log_return := snd log_parts.

Lemma log_guard_taken {F} (s : state 64 F) w :
eval s log_guard = Some (ValWord w) ->
exists idx, has_word s (strlit "d") idx /\ w2n idx < 64.
Proof.
change log_guard with (@Cmp 64 Lower (panLang.Shift ast.Lsl (Const (n2w 1)) (Var Local (strlit "d"))) (Var Local (strlit "n"))).
cbn [eval]. destruct (FLOOKUP (locals s) (strlit "d")) as [[[idx]|fs|nm fs]|] eqn:I; try discriminate.
unfold wordLang.word_sh. change (dimindex 64) with 64.
destruct (N.leb_spec 64 (w2n idx)) as [bad|ok].
- assert (Z : (w2n idx =? 0) = false) by (apply N.eqb_neq; lia).
rewrite Z; discriminate.
- intros _. exists idx; split; [exact I|exact ok].
Qed.
Theorem ceil_log_cost {F} : @guest_budget F (function_body guestFn_ceil_log2) 64.
Proof.
intros s C. set (i := strlit "d"). change (function_body guestFn_ceil_log2) with
(Dec i One (Const (n2w 0)) (Seq (While log_guard log_step) log_return)).
apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta. set (entry := set_locals _ s).
apply (seq_budget_at _ _ entry 64 0).
- pose proof (ordered_counter_cost w2n i log_guard log_step 1 64 0 (fun _ : state 64 F => True)
eq_refl eq_refl ltac:(intros w L; unfold word_add; rewrite w2n_n2w; change (w2n (n2w 1 : word 64)) with 1;
apply N.mod_small; change (w2n w+1 < 18446744073709551616); lia)
(fun _ => True) (fun _ _ => Logic.I) (fun s w _ _ E _ => log_guard_taken s w E)
(fun _ _ _ _ => Logic.I) (fun s _ => source_cost_sound log_step 0 eq_refl (dec_clock s))
entry Logic.I Logic.I) as B.
assert (D : has_word entry i (n2w 0)) by (unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity).
rewrite (ordered_index_word _ _ _ _ D) in B. exact B.
- intros t _. exact (source_cost_sound log_return 0 eq_refl t).
Qed.

Local Transparent guest_table guestAst.
Example log_decl : FLOOKUP guest_table (strlit "ceil_log2") =
Some ([(strlit "n",One)],(function_body guestFn_ceil_log2,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Theorem ceil_log_callee {F} : @callee_budget F (strlit "ceil_log2") 64.
Proof. exact (checked_callee _ _ _ _ _ log_decl ceil_log_cost). Qed.
End Qz16.

Module Qz17.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Import Qz12 Qzb Qz15 Qz16.
Definition mapped {F} (s : state 64 F) := code s = guest_table /\ memaddrs s = ordinaryDomain.
Lemma mapped_preserved {F} p (s t : state 64 F) r :
evaluate (p,s) = (r,t) -> mapped s -> mapped t.
Proof. intros E [C D]. split; [exact (eq_trans (evaluate_code_invariant _ _ _ _ E) C)|
exact (eq_trans (proj1 (evaluate_invariants _ _ _ _ E)) D)]. Qed.
Definition mapped_budget {F} (p : prog 64) (cost : N) := forall s : state 64 F,
mapped s -> clock s <= cost+clock (snd (evaluate (p,s))).
Definition mapped_callee {F} f cost := forall (args : list (panSem.v 64)) p ls sh,
lookup_code guest_table f args = Some (p,(ls,sh)) -> @mapped_budget F p cost.

Lemma checked_mapped_callee {F} f params body ret m :
FLOOKUP guest_table f = Some (params,(body,ret)) -> @mapped_budget F body m ->
@mapped_callee F f m.
Proof.
intros decl B args p ls sh E. unfold lookup_code in E. rewrite decl in E.
destruct (_ && _)%bool; [|discriminate E]. injection E as <- <- <-. exact B.
Qed.

Lemma mapped_binding {F} key shape f args tail m n :
@mapped_callee F f m -> @mapped_budget F tail n ->
@mapped_budget F (DecCall key shape f args tail) (1+m+n).
Proof.
intros callee cont s C. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|cbn [snd]; lia]. rewrite (proj1 C).
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|cbn [snd]; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
rewrite fix_clock_evaluate. specialize (callee _ _ _ _ L (set_locals ls (dec_clock s)) C).
destruct (evaluate (p,_)) as [[r|] t] eqn:E;
cbn [snd clock set_locals dec_clock set_clock] in callee.
2: cbn [snd]; lia.
destruct r; try (cbn [clock snd set_locals empty_locals]; lia).
destruct (_ && _)%bool; [|cbn [snd]; lia].
match goal with |- context [evaluate (tail,?entry)] =>
specialize (cont entry (mapped_preserved _ _ _ _ E C));
destruct (evaluate (tail,entry)) end.
cbn [snd clock set_var set_locals] in *; lia.
Qed.

Lemma mapped_seq {F} p q m n : @mapped_budget F p m -> @mapped_budget F q n ->
@mapped_budget F (Seq p q) (m+n).
Proof. intros P Q s C. apply seq_budget_at; [exact (P _ C)|].
intros t E. apply Q; exact (mapped_preserved _ _ _ _ E C). Qed.

Lemma mapped_decl {F} i sh e p n : @mapped_budget F p n -> @mapped_budget F (Dec i sh e p) n.
Proof. intros P s C. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s e) as [v|]; [|cbn [snd]; lia]. destruct (bool_decide _); [|cbn [snd]; lia].
specialize (P (set_locals (locals s |+ (i,v)) s) C). destruct (evaluate (p,_)); exact P.
Qed.

Lemma mapped_discard {F} f args m : @mapped_callee F f m ->
@mapped_budget F (Call (Some (None,None)) f args) (1+m).
Proof. intros P s C. apply call_without_handler_cost; [exact Logic.I|].
intros vs p ls sh L. rewrite (proj1 C) in L. exact (P _ _ _ _ L (set_locals ls (dec_clock s)) C). Qed.

Theorem mapped_handled_call {F} dest tag slot handler fname args m n (s : state 64 F)
(callee_bound : forall vs p ls sh,
lookup_code (code s) fname vs = Some (p,(ls,sh)) ->
let entry := set_locals ls (dec_clock s) in clock entry <= m + clock (snd (evaluate (p,entry))))
(start : mapped s) (handler_bound : forall t : state 64 F, mapped t ->
clock t <= n + clock (snd (evaluate (handler,t)))) :
clock s <= 1+m+n + clock (snd (evaluate (Call (Some (dest,Some (tag,(slot,handler)))) fname args,s))).
Proof.
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP (eval s) args) as [vs|]; [|cbn [snd]; lia].
destruct (lookup_code (code s) fname vs) as [[p [ls sh]]|] eqn:L; [|cbn [snd]; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate. specialize (callee_bound _ _ _ _ L). cbv zeta in callee_bound.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [[r|] t] eqn:E;
cbn [clock snd set_locals dec_clock set_clock] in callee_bound.
all: try (cbn [snd]; lia).
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct.
destruct r; try (cbn [clock snd empty_locals set_locals]; lia).
- destruct (negb _); [cbn [snd]; lia|]. destruct dest as [[kind key]|]; [|cbn [clock snd set_locals]; lia].
destruct (is_valid_value _ _ _ _); [destruct kind|]; cbn [snd clock set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
- destruct (bool_decide _); [|cbn [snd clock empty_locals set_locals]; lia].
destruct (FLOOKUP _ _) as [shape|]; [|cbn [snd]; lia].
destruct (_ && _)%bool; [|cbn [snd]; lia].
match goal with |- context [evaluate (handler,?u)] =>
specialize (handler_bound u (mapped_preserved _ _ _ _ E start)); destruct (evaluate (handler,u)) end.
cbn [snd clock set_var upd_locals set_locals] in *; lia.
Qed.
Lemma mapped_caught {F} dest tag slot handler f args m n : @mapped_callee F f m ->
@mapped_budget F handler n ->
@mapped_budget F (Call (Some (dest,Some (tag,(slot,handler)))) f args) (1+m+n).
Proof. intros P H s C. apply mapped_handled_call.
- intros vs p ls sh L. rewrite (proj1 C) in L. exact (P _ _ _ _ L (set_locals ls (dec_clock s)) C).
- exact C.
- exact H.
Qed.

Lemma mapped_unsigned {F} i rhs body b n :
@mapped_budget F body b -> counter_price i (literal_limit rhs) body b = Some n ->
@mapped_budget F (While (Cmp Lower (Var Local i) rhs) body) n.
Proof.
intros B check. unfold counter_price in check. destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check].
destruct (N.ltb_spec (literal_limit rhs+(stride-1)) (dimword 64)); [|discriminate check].
injection check as <-. intros s C.
pose proof (counter_loop_cost i rhs body stride (literal_limit rhs) b (@mapped F)
D ltac:(assumption) ltac:(assumption) (fun st w _ E => literal_limit_sound st _ _ E)
ltac:(intros st t G E; exact (mapped_preserved _ _ _ _ E G))
(fun st G => B (dec_clock st) G) s C) as bounded.
eapply N.le_trans; [exact bounded|]. apply N.add_le_mono_r, N.mul_le_mono_l.
unfold visits. apply N.Div0.div_le_mono; lia.
Qed.

Lemma mapped_signed {F} i rhs body b n :
@mapped_budget F body b -> counter_price i (signed_limit rhs) body b = Some n ->
@mapped_budget F (While (Cmp Less (Var Local i) rhs) body) n.
Proof.
intros B check. unfold counter_price in check.
destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check].
destruct (N.ltb_spec (signed_limit rhs+(stride-1)) (dimword 64)); [|discriminate check].
injection check as <-. intros s C.
pose proof (ordered_counter_cost signed_index i (Cmp Less (Var Local i) rhs) body stride
(signed_limit rhs) b (@mapped F) D ltac:(assumption)
(fun w L => signed_index_step w stride (signed_limit rhs) L ltac:(assumption))
(fun _ => True) (fun _ _ => Logic.I)
(fun t w _ _ E nz => signed_guard_taken t i rhs w E nz)
(fun t u G E => mapped_preserved _ _ _ _ E G)
(fun t G => B (dec_clock t) G) s C Logic.I) as bounded.
eapply N.le_trans; [exact bounded|]. apply N.add_le_mono_r,N.mul_le_mono_l.
unfold visits; apply N.Div0.div_le_mono; lia.
Qed.

Definition mapped_sound {F} (m : summary_map) :=
forall f b, FLOOKUP m f = Some b -> @mapped_callee F f b.

Lemma mapped_test {F} g l r m n : @mapped_budget F l m -> @mapped_budget F r n ->
@mapped_budget F (If g l r) (N.max m n).
Proof.
intros L R s C. specialize (L _ C); specialize (R _ C).
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s g) as [[[v]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (bool_decide _); cbn [negb]; lia.
Qed.

Local Opaque init_rule source_cost.
Theorem mapped_summarize {F} m (sound : @mapped_sound F m) p n :
summarize m p = Some n -> @mapped_budget F p n.
Proof.
revert p n. fix IH 1. intros p bound check. destruct p; cbn [summarize] in check.
all: match type of check with context [init_rule ?q] =>
destruct (init_rule q) as [special|] eqn:price; [injection check as <-; intros st C; exact (init_rule_sound _ _ price st (proj1 C))|] end.
all: try solve [intros s _; exact (source_cost_sound _ _ check s)].
- apply mapped_decl, IH; exact check.
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply mapped_seq; [apply IH; exact X|apply IH; exact Y].
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply mapped_test; [apply IH; exact X|apply IH; exact Y].
- destruct e; try discriminate check. destruct c; try discriminate check;
destruct e1; try discriminate check; destruct v; try discriminate check;
destruct (summarize m p) as [b|] eqn:B; try discriminate check.
all: first [eapply mapped_signed|eapply mapped_unsigned]; [apply IH; exact B|exact check].
- destruct (FLOOKUP m m0) as [b|] eqn:B.
+ destruct o as [[dest [[tag [slot h]]|]]|].
* destruct (summarize m h) as [k|] eqn:K; [|discriminate check].
injection check as <-. apply mapped_caught; [exact (sound _ _ B)|].
apply IH; exact K.
* injection check as <-. intros s C. apply call_without_handler_cost; [exact Logic.I|].
intros vs q ls sh E. rewrite (proj1 C) in E. exact (sound _ _ B _ _ _ _ E (set_locals ls (dec_clock s)) C).
* injection check as <-. intros s C. apply call_without_handler_cost; [exact Logic.I|].
intros vs q ls sh E. rewrite (proj1 C) in E. exact (sound _ _ B _ _ _ _ E (set_locals ls (dec_clock s)) C).
+ destruct o as [[dest [[tag [slot h]]|]]|]; discriminate check.
- match type of check with context [FLOOKUP m ?called] => destruct (FLOOKUP m called) as [b|] eqn:B end; [|discriminate check].
destruct (summarize m p) as [k|] eqn:K; [|discriminate check]. injection check as <-.
apply mapped_binding; [exact (sound _ _ B)|apply IH; exact K].
Qed.

Lemma mapped_add {F} m f : @mapped_sound F m -> @mapped_sound F (add_summary m f).
Proof.
intro S. unfold add_summary. destruct (FLOOKUP m f); [exact S|].
destruct (FLOOKUP guest_table f) as [[params [body ret]]|] eqn:L; [|exact S].
destruct (summarize m body) eqn:B; [|exact S]. intros g price E. rewrite FLOOKUP_UPDATE in E.
destruct (decide _) as [->|other].
- injection E as <-. exact (checked_mapped_callee _ _ _ _ _ L (mapped_summarize _ S _ _ B)).
- exact (S _ _ E).
Qed.

Lemma mapped_pass {F} ds m : @mapped_sound F m -> @mapped_sound F (summary_pass m ds).
Proof.
revert m; induction ds as [|d ds IH]; intros m S; [exact S|].
apply IH; destruct d; try exact S. apply mapped_add; exact S.
Qed.

Lemma lift_unconditional {F} f n : @callee_budget F f n -> @mapped_callee F f n.
Proof. intros P args body ls sh L s [C D]; exact (P _ _ _ _ L s C). Qed.
Lemma put_mapped {F} (m : summary_map) f n :
@mapped_sound F m -> @mapped_callee F f n -> @mapped_sound F (m |+ (f,n)).
Proof. intros S P g k E. rewrite FLOOKUP_UPDATE in E. destruct (decide _) as [->|neq].
- injection E as <-; exact P.
- exact (S _ _ E).
Qed.
Definition memory_seed := decode_table |+ (strlit "ceil_log2",64)
|+ (strlit "memcpy",39853227350) |+ (strlit "memzero",39853227350).
Lemma memory_seed_sound {F} : @mapped_sound F memory_seed.
Proof.
unfold memory_seed. apply put_mapped.
- apply put_mapped.
+ apply put_mapped.
* intros f b E. apply lift_unconditional. exact (decode_table_sound f b E).
* apply lift_unconditional,ceil_log_callee.
+ eapply checked_mapped_callee; [exact (proj2 scan_code_lookup)|]. intros s [_ D].
exact (guest_memory_budget _ (proj1 checked_memory_routines) s D).
- eapply checked_mapped_callee; [exact (proj1 scan_code_lookup)|]. intros s [_ D].
exact (guest_memory_budget _ (proj2 checked_memory_routines) s D).
Qed.
Definition memory_table := summary_pass (summary_pass memory_seed guestAst) guestAst.
Lemma memory_table_sound {F} : @mapped_sound F memory_table.
Proof. apply mapped_pass,mapped_pass,memory_seed_sound. Qed.
End Qz17.

Module Qz18.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz17.
Fixpoint first_loop (p : prog 64) : option (exp 64 * prog 64) :=
match p with
| While g b => Some (g,b)
| Dec _ _ _ q | DecCall _ _ _ _ q => first_loop q
| Seq l r | If _ l r => match first_loop l with Some x => Some x | None => first_loop r end
| _ => None end.
Definition merkle_loop := match first_loop (function_body guestFn_merkleize) with
| Some (g,b) => While g b | None => panLang.Skip end.
Definition merkle_row := match merkle_loop with While _ b => b | _ => panLang.Skip end.
Definition pair_body := match first_loop merkle_row with Some (_,b) => b | None => panLang.Skip end.
Definition pair_call := match pair_body with Seq c _ => c | _ => panLang.Skip end.
Definition cur := strlit "cur".
Definition half := strlit "half".
Definition j := strlit "j".
Definition row_guard : exp 64 := Cmp Less (Const (n2w 1)) (Var Local cur).
Definition pair_guard : exp 64 := Cmp Less (Var Local j) (Var Local half).
Definition half_expr : exp 64 := panLang.Shift ast.Lsr (Var Local cur) (Const (n2w 1)).
Definition row_tail := Assign Local cur (Var Local half) : prog 64.
Example row_structure : merkle_row = Dec half One half_expr (Dec j One (Const (n2w 0))
(Seq (While pair_guard pair_body) row_tail)).
Proof. reflexivity. Qed.
Lemma halved_word {F} (s : state 64 F) w : has_word s cur w ->
eval s half_expr = Some (ValWord (word_lsr w 1)).
Proof. intro C. cbn [half_expr eval]. rewrite C; reflexivity. Qed.
Lemma pair_no_break {F} (s t : state 64 F) : evaluate (pair_body,s) <> (Some panSem.Break,t).
Proof.
intro E. change pair_body with (Seq pair_call (Assign Local j (increment j (n2w 1)))) in E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
destruct (evaluate (pair_call,s)) as [[r|] u] eqn:C.
- injection E as -> ->. rewrite evaluate_eqn in C.
change pair_call with (discard "sha256_pair" [Op Add [local_arg "buf";Panop Mul [local_arg "j";Const (n2w 64)]];
Op Add [local_arg "buf";Panop Mul [local_arg "j";Const (n2w 64)];Const (n2w 32)];
Op Add [local_arg "buf";Panop Mul [local_arg "j";Const (n2w 32)]]]) in C.
cbn [discard evaluate_body] in C.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate C].
destruct (lookup_code _ _ _) as [[p [ls sh]]|]; [|discriminate C].
destruct (clock s =? 0); [discriminate C|]. rewrite fix_clock_evaluate in C.
destruct (evaluate (p,_)) as [[r|] st]; try discriminate C; destruct r; try discriminate C.
destruct (negb _); discriminate C.
- rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval u _) as [v|]; [destruct (is_valid_value _ _ _ _)|]; discriminate E.
Qed.

Lemma loop_local_frame {F} i g b :
counter_effect i b = Some 0 -> (forall s t : state 64 F, evaluate (b,s) <> (Some panSem.Break,t)) ->
forall (s : state 64 F) w, has_word s i w ->
let '(r,t) := evaluate (While g b,s) in effect_post i w r t.
Proof.
intros frame no_break s. remember (clock s) as n eqn:N; revert s N.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s -> w W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval s g) as [[[u]|fs|nm fs]|]; try exact Logic.I.
destruct (negb _); [|exact W]. destruct (clock s =? 0) eqn:Z; [exact Logic.I|]. apply N.eqb_neq in Z.
pose proof (counter_effect_sound _ _ _ frame (dec_clock s) w W) as K.
destruct (evaluate (b,dec_clock s)) as [[r|] v] eqn:R; rewrite (proj1 WORD_ADD_0) in K.
- destruct r; try exact Logic.I; try contradiction. exfalso; exact (no_break _ _ R).
- pose proof (evaluate_clock _ _ _ _ R) as C. cbn [clock dec_clock set_clock] in C.
exact (IH (clock v) ltac:(lia) v eq_refl w K).
Qed.
Import Qzd.
Lemma row_cost {F} (s : state 64 F) w : code s = guest_table -> has_word s cur w ->
clock s <= 2*(w2n w/2) + clock (snd (evaluate (merkle_row,s))).
Proof.
intros C W. rewrite row_structure. apply dec_word_budget with (w:=word_lsr w 1); [exact (halved_word _ _ W)|].
cbv zeta. apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta. set (entry := set_locals _ _).
rewrite <- (N.add_0_r (2*(w2n w/2))). apply seq_budget_at.
- change (w2n w/2) with (w2n w/2^1). rewrite <- (w2n_lsr w 1). apply (signed_length_loop j half pair_body _ 1); try reflexivity.
+ exact (startup_tree_sound 16 pair_body 1 eq_refl).
+ exact C.
- intros t E; exact (source_cost_sound row_tail 0 eq_refl t).
Qed.

Lemma row_progress {F} (s : state 64 F) w : has_word s cur w ->
let '(r,t) := evaluate (merkle_row,s) in effect_post cur (word_lsr w 1) r t.
Proof.
intros W. rewrite row_structure,evaluate_eqn; cbn [evaluate_body]. rewrite (halved_word _ _ W).
destruct (bool_decide _); [|exact Logic.I]. set (outer := set_locals _ s).
rewrite (evaluate_eqn (Dec _ _ _ _)); cbn [evaluate_body eval].
destruct (bool_decide _); [|exact Logic.I]. set (entry := set_locals _ outer).
rewrite (evaluate_eqn (Seq _ _)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
assert (H : has_word entry half (word_lsr w 1)).
{ unfold has_word,entry,outer; cbn [locals set_locals]; rewrite !FLOOKUP_UPDATE; reflexivity. }
pose proof (loop_local_frame half pair_guard pair_body eq_refl pair_no_break entry _ H) as Fm.
destruct (evaluate (While pair_guard pair_body,entry)) as [[r|] t] eqn:L.
- destruct r; exact Logic.I || contradiction.
- cbn [effect_post] in Fm. rewrite (evaluate_eqn row_tail). cbn [row_tail evaluate_body eval]. rewrite Fm.
destruct (is_valid_value _ _ _ _); [|exact Logic.I].
unfold effect_post,has_word; cbn [set_kvar set_var set_locals locals].
change (FLOOKUP (res_var (res_var ((locals t) |+ (cur,ValWord (word_lsr w 1)))
(j,FLOOKUP (locals outer) j)) (half,FLOOKUP (locals s) half)) cur = Some (ValWord (word_lsr w 1))).
unfold res_var; destruct (FLOOKUP (locals outer) j), (FLOOKUP (locals s) half);
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB,?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB,?FLOOKUP_UPDATE; reflexivity.
Qed.

Lemma merkle_rows_cost {F} (s : state 64 F) w : code s = guest_table -> has_word s cur w ->
clock s <= 3*w2n w+clock (snd (evaluate (While row_guard merkle_row,s))).
Proof.
remember (w2n w) as n eqn:R. revert s w R.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s w -> C W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
cbn [row_guard eval]; rewrite W. cbn [ValWord word_cmp]. rewrite word_lt_Zs.
destruct (Z.ltb_spec (Zs (n2w 1 : word 64)) (Zs w)) as [positive|stop].
2: change (negb (bool_decide ((n2w 0 : word 64)=n2w 0))) with false; cbn [snd]; lia.
change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
assert (two : 2 <= w2n w).
{ change (1 < Zs w)%Z in positive; unfold Zs in positive; destruct (_ <=? _); lia. }
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
pose proof (row_cost (dec_clock s) w C W) as B. pose proof (row_progress (dec_clock s) w W) as P.
destruct (evaluate (merkle_row,dec_clock s)) as [[r|] t] eqn:E; cbn [clock dec_clock set_clock snd] in B.
- destruct r; cbn [effect_post snd] in *; try contradiction; lia.
- assert (half_size : w2n (word_lsr w 1) = w2n w/2) by (rewrite w2n_lsr; reflexivity).
specialize (IH (w2n (word_lsr w 1)) ltac:(rewrite half_size; lia) t (word_lsr w 1) eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ E) C) P).
rewrite half_size in IH; lia.
Qed.
Theorem mapped_merkle_loop {F} : @mapped_budget F merkle_loop (3*(dimword 64-1)).
Proof.
intros s [C D]. change merkle_loop with (While row_guard merkle_row).
destruct (FLOOKUP (locals s) cur) as [[[w]|fs|nm fs]|] eqn:W.
- pose proof (merkle_rows_cost s w C W) as B. pose proof (w2n_lt w); lia.
- rewrite evaluate_eqn; cbn [evaluate_body row_guard eval]. rewrite W; change (clock s <= 55340232221128654845+clock s); apply N.le_add_l.
- rewrite evaluate_eqn; cbn [evaluate_body row_guard eval]. rewrite W; change (clock s <= 55340232221128654845+clock s); apply N.le_add_l.
- rewrite evaluate_eqn; cbn [evaluate_body row_guard eval]. rewrite W; change (clock s <= 55340232221128654845+clock s); apply N.le_add_l.
Qed.

(** Follow a chosen path to a subprogram with its own semantic bound.
    The remaining siblings and the calls surrounding the site are reflected. *)
Inductive edge := nested | left_seq | right_seq.
Fixpoint site (path : list edge) (p : prog 64) : prog 64 :=
match path with [] => p | h::tail =>
match h,p with
| nested,Dec _ _ _ q | nested,DecCall _ _ _ _ q => site tail q
| left_seq,Seq l _ => site tail l | right_seq,Seq _ r => site tail r
| _,_ => panLang.Skip end end.

Fixpoint surround_price (m : summary_map) (path : list edge) (p : prog 64) (n : N) :=
match path with [] => Some n | h::tail =>
match h,p with
| nested,Dec _ _ _ q => surround_price m tail q n
| nested,DecCall _ _ f _ q => both_cost (fun b k => 1+b+k) (FLOOKUP m f) (surround_price m tail q n)
| left_seq,Seq l r => both_cost N.add (surround_price m tail l n) (summarize m r)
| right_seq,Seq l r => both_cost N.add (summarize m l) (surround_price m tail r n)
| _,_ => None end end.
Lemma surround_sound {F} m path p n b : @mapped_sound F m ->
@mapped_budget F (site path p) n -> surround_price m path p n = Some b -> @mapped_budget F p b.
Proof.
intros S. revert p b. induction path as [|edge path IH]; intros p b core check.
- injection check as <-. exact core.
- destruct edge; destruct p; cbn [surround_price] in check; try discriminate check; cbn [site] in core.
+ apply mapped_decl; exact (IH _ _ core check).
+ match type of check with context [FLOOKUP m ?name] => destruct (FLOOKUP m name) as [c|] eqn:L end; [|discriminate check].
destruct (surround_price m path p n) as [k|] eqn:Q; [|discriminate check].
injection check as <-. apply mapped_binding; [exact (S _ _ L)|exact (IH _ _ core Q)].
+ destruct (surround_price m path p1 n) as [k|] eqn:Q; [|discriminate check].
destruct (summarize m p2) as [c|] eqn:A; [|discriminate check].
injection check as <-. apply mapped_seq; [exact (IH _ _ core Q)|exact (mapped_summarize _ S _ _ A)].
+ destruct (summarize m p1) as [c|] eqn:A; [|discriminate check].
destruct (surround_price m path p2 n) as [k|] eqn:Q; [|discriminate check].
injection check as <-. apply mapped_seq; [exact (mapped_summarize _ S _ _ A)|exact (IH _ _ core Q)].
Qed.
Definition row_path := [nested;nested;nested;right_seq;nested;nested;nested;right_seq;right_seq;nested;left_seq].
Definition merkle := function_body guestFn_merkleize.
Example actual_row_site : site row_path merkle = merkle_loop.
Proof. reflexivity. Qed.
Definition merkle_price := surround_price memory_table row_path merkle (3*(dimword 64-1)).

Example merkle_price_checked : merkle_price = Some 92233720448254212923.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example merkle_decl : FLOOKUP guest_table (strlit "merkleize") =
Some ([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(merkle,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst memory_table.
Theorem merkle_cost {F} : @mapped_callee F (strlit "merkleize") 92233720448254212923.
Proof.
eapply checked_mapped_callee; [exact merkle_decl|].
apply (surround_sound memory_table row_path merkle (3*(dimword 64-1)) _ memory_table_sound).
- rewrite actual_row_site; exact mapped_merkle_loop.
- exact merkle_price_checked.
Qed.
End Qz18.

Module Qz19.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9.
Local Opaque guest_table guestAst.


Import Classical.
Import alignment.

Import SourceSemantics Parameters.
Import Qz12 Qz17.
Definition writable_base (w : word 64) := sourceBase <= w2n w < heapEnd.
Definition failed (r : option (panSem.result 64)) :=
match r with Some panSem.Error | Some panSem.TimeOut => True | _ => False end.
Definition fails {F} (s : state 64 F) p := failed (fst (evaluate (p,s))).
Lemma fail_sequence {F} p q (s : state 64 F) :
fails s p -> fails s (Seq p q).
Proof. unfold fails. rewrite (evaluate_eqn (Seq p q)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (evaluate (p,s)) as [[r|] t]; [destruct r|]; cbn [fst failed]; tauto. Qed.
Lemma stores_finish {F} p (s : state 64 F) : store_body p = true ->
match fst (evaluate (p,s)) with None | Some panSem.Error => True | _ => False end.
Proof.
revert s. induction p; intros st C; try discriminate C; rewrite evaluate_eqn; cbn [evaluate_body]; rewrite ?fix_clock_evaluate.
all: try solve [repeat first [exact Logic.I | progress cbn [fst] | match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end | match goal with |- context [match ?x with _ => _ end] => lazymatch x with context [match _ with _ => _ end] => fail | fst _ => fail | _ => destruct x end end]].
apply Bool.andb_true_iff in C as [L R]. specialize (IHp1 st L).
destruct (evaluate (p1,st)) as [[r|] mid]; [destruct r; exact IHp1|exact (IHp2 _ R)].
Qed.
Lemma guarded_store_fails {F} p stride (s : state 64 F) base :
scan_checks p stride -> 0 < stride <= 32 -> memaddrs s = ordinaryDomain ->
cursor s (strlit "i") (strlit "n") 0 32 -> has_word s (strlit "dst") base ->
~ writable_base base -> fails s (chunk (strlit "i") (strlit "n") stride p).
Proof.
intros [head [frame [delta [stores zero]]]] small D [I Nw] B outside.
unfold fails,chunk. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (chunk_guard_eval s (strlit "i") (strlit "n") stride true 0 32 (conj I Nw) ltac:(lia)
ltac:(change (32+stride<18446744073709551616); lia) ltac:(discriminate)).
assert (small' : (0+stride <=? 32) = true) by (apply N.leb_le; lia).
rewrite small'. change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
destruct (clock s =? 0); [exact Logic.I|].
pose proof (stores_finish p (dec_clock s) stores) as outcome.
destruct (evaluate (p,dec_clock s)) as [[r|] t] eqn:E; [destruct r; exact Logic.I || contradiction|].
destruct (first_store_address p (dec_clock s) t head D E) as [w [A inside]].
rewrite (dst_index_value (dec_clock s) _ _ B I),(proj1 WORD_ADD_0) in A. injection A as <-.
contradiction.
Qed.

Definition memcpy_parts := match recover_scan guestFn_memcpy with Some p => p | None =>
Build_scan_parts (Const (n2w 0)) panLang.Skip panLang.Skip panLang.Skip panLang.Skip (Const (n2w 0)) end.
Theorem memcpy_requires_destination {F} (s : state 64 F) base :
memaddrs s = ordinaryDomain -> has_word s (strlit "dst") base -> has_word s (strlit "n") (n2w 32) ->
~ writable_base base -> fails s (function_body guestFn_memcpy).
Proof.
intros D B Nw outside. change (function_body guestFn_memcpy) with (scan_program (strlit "i") (strlit "n") memcpy_parts).
unfold fails,scan_program. rewrite evaluate_eqn; cbn [evaluate_body eval].
destruct (bool_decide _); [|exact Logic.I]. set (entry := set_locals _ s).
assert (I : cursor entry (strlit "i") (strlit "n") 0 32).
{ split; unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity || exact Nw. }
assert (dst : has_word entry (strlit "dst") base).
{ unfold entry,has_word; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; exact B. }
assert (W : fails entry (chunk (strlit "i") (strlit "n") 32 (wide_block memcpy_parts))).
{ apply (guarded_store_fails _ _ _ base); try (repeat split; reflexivity); assumption || lia. }
assert (Y : fails entry (chunk (strlit "i") (strlit "n") 8 (byte_block memcpy_parts))).
{ apply (guarded_store_fails _ _ _ base); try (repeat split; reflexivity); assumption || lia. }
pose proof (fail_sequence _ (chunk (strlit "i") (strlit "n") 8 (word_block memcpy_parts)) _ W) as A.
pose proof (fail_sequence _ _ _ Y : fails entry (scan_suffix (strlit "i") (strlit "n") memcpy_parts)) as Z.
rewrite (evaluate_eqn (Seq (If _ _ _) _)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (If _ _ _)); cbn [evaluate_body].
destruct (eval entry (alignment_test memcpy_parts)) as [[[w]|fs|nm fs]|]; try exact Logic.I.
destruct (negb _).
- unfold fails in A. destruct (evaluate (Seq (chunk _ _ _ _) _,entry)) as [[r|] u]; [destruct r|]; exact Logic.I || contradiction.
- rewrite (evaluate_eqn panLang.Skip). cbn [evaluate_body]. unfold fails in Z.
destruct (evaluate (scan_suffix _ _ _,entry)) as [[r|] u]; [destruct r|]; exact Logic.I || contradiction.
Qed.

Theorem memcpy_call_requires_destination {F} (s : state 64 F) dst src base :
mapped s -> eval s dst = Some (ValWord base) -> ~writable_base base ->
fails s (discard "memcpy" [dst;src;Const (n2w 32)]).
Proof.
intros [C D] B outside. unfold fails,discard. rewrite evaluate_eqn; cbn [evaluate_body extra.OPT_MMAP eval].
rewrite B; destruct (eval s src) as [v|]; [|exact Logic.I].
unfold lookup_code. rewrite C,(proj2 scan_code_lookup).
cbn [option.OPTION_BIND].
destruct (_ && _)%bool; [|exact Logic.I]. destruct (clock s =? 0); [exact Logic.I|].
rewrite fix_clock_evaluate.
match goal with |- context [evaluate (function_body guestFn_memcpy,?entry)] =>
pose proof (memcpy_requires_destination entry base D eq_refl eq_refl outside) as Fm;
unfold fails in Fm; destruct (evaluate (function_body guestFn_memcpy,entry)) as [[r|] u];
[destruct r|]; exact Logic.I || contradiction end.
Qed.
End Qz19.

Module Qz1a.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz19 Qz12 Qz17 Qz18.
Import Parameters SourceSemantics.
Definition no_value {F} (s : state 64 F) p :=
forall v t, evaluate (p,s) <> (Some (panSem.Return v),t).
Lemma binding_no_value {F} (s : state 64 F) key shape f args tail
(P : state 64 F -> Prop) :
(forall u v, mapped u -> P (set_var key v (set_locals (locals s) u))) ->
mapped s -> (forall t, mapped t -> P t -> no_value t tail) ->
no_value s (DecCall key shape f args tail).
Proof.
intros preserve start cont v t E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate E].
destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|discriminate E].
destruct (clock s =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [[r|] u] eqn:R; [|discriminate E].
destruct r; try discriminate E. destruct (_ && _)%bool; [|discriminate E].
pose proof (mapped_preserved _ _ _ _ R start) as U.
match type of E with context [evaluate (tail,?entry)] => specialize (cont entry U (preserve u _ U)); destruct (evaluate (tail,entry)) as [[rr|] st] eqn:K end; try discriminate E. destruct rr; try discriminate E. exact (cont _ _ K).
Qed.
Definition zero_bad {F} (w : word 64) (s : state 64 F) :=
has_word s (strlit "n") (n2w 0) /\ has_word s (strlit "out") w.
Lemma bad_merkle_zero {F} (s : state 64 F) out :
mapped s -> zero_bad out s -> ~writable_base out -> no_value s merkle.
Proof.
intros start [Nw O] bad.
repeat (apply (binding_no_value _ _ _ _ _ _ (zero_bad out)); [
intros u v _; split; unfold has_word; cbn [locals set_var set_locals]; rewrite FLOOKUP_UPDATE; assumption
|exact start|clear start s Nw O; intros s start [Nw O]]).
intros v t E. rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (If ?g ?l ?r,?st)] => rewrite (evaluate_eqn (If g l r)) in E end.
cbn [evaluate_body eval] in E; rewrite Nw in E.
change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true in E.
match type of E with context [evaluate (Seq (Call _ _ _) ?ret,?st)] =>
rewrite (evaluate_eqn (Seq _ ret)) in E end.
cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (Call _ _ [?dest;?src;_],?st)] =>
pose proof (memcpy_call_requires_destination st dest src out start O bad) as Fm;
unfold fails,discard in Fm; destruct (evaluate (Call _ _ [dest;src;_],st)) as [[r|] u];
[destruct r|]; try discriminate E; contradiction end.
Qed.

Lemma empty_merkle_destination {F} (s t : state 64 F) p n lim dest out :
mapped s -> eval s n = Some (ValWord (n2w 0)) -> eval s dest = Some (ValWord out) ->
evaluate (discard "merkleize" [p;n;lim;dest],s) = (None,t) -> writable_base out.
Proof.
intros start empty pointer E. destruct (Classical_Prop.classic (writable_base out)) as [ok|bad]; [exact ok|exfalso].
unfold discard in E. rewrite evaluate_eqn in E; cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite empty,pointer in E. destruct (eval s p) as [a|],(eval s lim) as [l|]; try discriminate E.
unfold lookup_code in E. rewrite (proj1 start),merkle_decl in E. cbn [option.OPTION_BIND] in E. match type of E with context [if ?condition then _ else _] => destruct condition end; [|discriminate E].
destruct (clock s =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (merkle,?entry)] =>
pose proof (bad_merkle_zero entry out start (conj eq_refl eq_refl) bad) as never;
destruct (evaluate (merkle,entry)) as [[r|] u] eqn:K end; try discriminate E.
destruct r; try discriminate E. exact (never _ _ K).
Qed.
End Qz1a.

Module Qz1b.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz17 Qz12 Qz18 Qz1a Qz19.
Import Parameters SourceSemantics.
Definition progressive := function_body guestFn_merkleize_progressive.
Definition build_path := [nested;nested;nested;nested;nested;nested;left_seq].
Definition build_loop := site build_path progressive.
Definition build_body := match build_loop with While _ b => b | _ => panLang.Skip end.
Definition roots := strlit "roots".
Definition kname := strlit "k".
Definition szname := strlit "size".
Definition cnt := strlit "cnt".
Definition off := strlit "off".
Definition slot_expr : exp 64 := Op Add [Var Local roots;Panop Mul [Var Local kname;Const (n2w 32)]].
Definition slot_addr (base k : word 64) := (base+k*n2w 32)%w.
Definition merkle_map := memory_table |+ (strlit "merkleize",92233720448254212923).
Lemma merkle_map_sound {F} : @mapped_sound F merkle_map.
Proof. apply put_mapped; [exact memory_table_sound|exact merkle_cost]. Qed.
Definition unit_build_price := summarize merkle_map build_body.

Definition build_parts := match build_body with Dec _ _ e (Seq guard (Seq (Call _ _ [p;_;_;_]) tail)) =>
(e,guard,p,tail) | _ => (Const (n2w 0),panLang.Skip,Const (n2w 0),panLang.Skip) end.
Definition count_expr := fst (fst (fst build_parts)).
Definition count_guard := snd (fst (fst build_parts)).
Definition build_ptr := snd (fst build_parts).
Definition bump := snd build_parts.
Definition subtree := discard "merkleize" [build_ptr;Var Local cnt;Var Local szname;slot_expr].
Example build_shape : build_body = Dec cnt One count_expr (Seq count_guard (Seq subtree bump)).
Proof. reflexivity. Qed.


Lemma discard_done {F} f args (s t : state 64 F) :
evaluate (Call (Some (None,None)) f args,s) = (None,t) ->
locals t = locals s /\ exists vs, extra.OPT_MMAP (eval s) args = Some vs.
Proof.
rewrite evaluate_eqn; cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|discriminate].
destruct (clock s =? 0); [discriminate|]. rewrite fix_clock_evaluate.
destruct (evaluate (q,_)) as [[r|] u]; try discriminate; destruct r; try discriminate.
destruct (negb _); [discriminate|]. intros [= <-]; split; [reflexivity|eauto].
Qed.
Lemma seq_done {F} a b (s t : state 64 F) :
evaluate (Seq a b,s) = (None,t) -> exists mid, evaluate (a,s) = (None,mid) /\ evaluate (b,mid) = (None,t).
Proof.
rewrite (evaluate_eqn (Seq a b)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (evaluate (a,s)) as [[r|] mid]; [discriminate|]. intro E; exists mid; auto.
Qed.
Lemma local_assignment {F} key e (s t : state 64 F) : evaluate (Assign Local key e,s) = (None,t) ->
exists v, eval s e = Some v /\ locals t = locals s |+ (key,v).
Proof.
rewrite evaluate_eqn; cbn [evaluate_body]. destruct (eval s e) as [v|]; [|discriminate].
destruct (is_valid_value _ _ _ _); [|discriminate]. intros [= <-]; exists v; auto.
Qed.
Lemma slot_value {F} (s : state 64 F) v : eval s slot_expr = Some v ->
exists base k, has_word s roots base /\ has_word s kname k /\ v=ValWord (slot_addr base k).
Proof.
cbn [slot_expr eval extra.OPT_MMAP]. destruct (FLOOKUP (locals s) roots) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) kname) as [[[k]|gs|nm' gs]|] eqn:K; try discriminate.
intro E. change (Some (ValWord (base+((k*n2w 32)+n2w 0))%w) = Some v) in E.
rewrite (proj1 WORD_ADD_0) in E. injection E as <-. exists base,k; repeat split; assumption.
Qed.

Definition fields {F} (s : state 64 F) base k sz :=
has_word s roots base /\ has_word s kname k /\ has_word s szname sz.
Lemma bump_fields {F} (s t : state 64 F) base k sz : fields s base k sz ->
evaluate (bump,s) = (None,t) -> fields t base (k+n2w 1)%w (word_lsl sz 2).
Proof.
intros [B [K S]] E. change bump with (Seq (Assign Local off (Op Add [Var Local off;Var Local szname]))
(Seq (Assign Local szname (panLang.Shift ast.Lsl (Var Local szname) (Const (n2w 2))))
(Assign Local kname (increment kname (n2w 1))))) in E.
destruct (seq_done _ _ _ _ E) as [u [A E2]]. destruct (seq_done _ _ _ _ E2) as [v [G H]].
destruct (local_assignment _ _ _ _ A) as [a [_ U]]. destruct (local_assignment _ _ _ _ G) as [b [V1 V2]].
destruct (local_assignment _ _ _ _ H) as [c [W1 W2]].
cbn [eval] in V1; rewrite U,FLOOKUP_UPDATE in V1. change (FLOOKUP (locals s) szname) with (FLOOKUP (locals s) szname) in V1.
change (match FLOOKUP (locals s) szname with Some (Val (Word w)) => Some (ValWord (word_lsl w 2)) | _ => None end = Some b) in V1.
rewrite S in V1; injection V1 as <-.
assert (Kv : has_word v kname k) by (unfold has_word; rewrite V2,U,!FLOOKUP_UPDATE; exact K).
rewrite (increment_eval _ _ _ _ Kv) in W1; injection W1 as <-.
unfold fields,has_word; rewrite W2,V2,U,!FLOOKUP_UPDATE; auto.
Qed.

Lemma clamp_count {F} (s t : state 64 F) : evaluate (count_guard,s) = (None,t) ->
exists sz, has_word s szname sz /\ (forall key, key <> cnt -> FLOOKUP (locals t) key = FLOOKUP (locals s) key) /\
(sz = n2w 0 -> has_word t cnt (n2w 0)).
Proof.
change count_guard with (@If 64 (Cmp Lower (Var Local szname) (Var Local cnt))
(Assign Local cnt (Var Local szname)) panLang.Skip).
rewrite (evaluate_eqn (If _ _ _)); cbn [evaluate_body eval].
destruct (FLOOKUP (locals s) szname) as [[[sz]|fs|nm fs]|] eqn:S,
(FLOOKUP (locals s) cnt) as [[[c]|gs|nm' gs]|] eqn:C; try discriminate.
cbn [ValWord word_cmp]; rewrite word_lo_w2n.
destruct (N.ltb_spec (w2n sz) (w2n c)) as [lt|ge].
- change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
intro E. destruct (local_assignment _ _ _ _ E) as [v [V L]]. cbn [eval] in V; rewrite S in V; injection V as <-.
exists sz; split; [exact S|]. split.
+ intros key neq; rewrite L,FLOOKUP_UPDATE; destruct (decide _); congruence.
+ intros ->. unfold has_word; rewrite L,FLOOKUP_UPDATE; reflexivity.
- change (negb (bool_decide ((n2w 0 : word 64)=n2w 0))) with false.
rewrite (evaluate_eqn panLang.Skip); cbn [evaluate_body]. intros [= <-].
exists sz; split; [exact S|]. split; [reflexivity|].
intros ->; change (w2n c <= 0) in ge. assert (c=n2w 0) by (apply word_eq_w2n; change (w2n c=0); lia).
subst; exact C.
Qed.
Lemma fields_at_lookup {F} (s t : state 64 F) base k sz :
(forall x, x<>cnt -> FLOOKUP (locals t) x = FLOOKUP (locals s) x) ->
fields s base k sz -> fields t base k sz.
Proof.
intros lookup [B [K S]]. unfold fields,has_word; rewrite !lookup by discriminate. auto.
Qed.
Lemma build_progress {F} (s t : state 64 F) : mapped s ->
evaluate (build_body,s) = (None,t) ->
exists base k sz, fields s base k sz /\ fields t base (k+n2w 1)%w (word_lsl sz 2) /\
(sz=n2w 0 -> writable_base (slot_addr base k)).
Proof.
intros M E. rewrite build_shape,evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s count_expr) as [c|]; [|discriminate E]. destruct (bool_decide _); [|discriminate E].
set (entry := set_locals (locals s |+ (cnt,c)) s) in E.
destruct (evaluate (Seq count_guard (Seq subtree bump),entry)) as [[r|] final] eqn:P; [discriminate E|].
injection E as <-. destruct (seq_done _ _ _ _ P) as [u [G Q]].
destruct (clamp_count _ _ G) as [sz [Se [keep zero]]].
destruct (seq_done _ _ _ _ Q) as [v [A B]]. destruct (discard_done _ _ _ _ A) as [local_v [vs args]].
cbn [extra.OPT_MMAP] in args.
destruct (eval u build_ptr), (eval u (Var Local cnt)), (eval u (Var Local szname)),
(eval u slot_expr) as [value|] eqn:dest; try discriminate args.
destruct (slot_value _ _ dest) as [base [k [Bu [Ku ->]]]].
assert (Se' : has_word u szname sz) by (unfold has_word; rewrite keep by discriminate; exact Se).
assert (at_u : fields u base k sz) by (repeat split; assumption).
assert (at_v : fields v base k sz) by (apply (fields_at_lookup u); [intros; now rewrite local_v|exact at_u]).
pose proof (bump_fields _ _ _ _ _ at_v B) as post.
assert (initial : fields s base k sz).
{ apply (fields_at_lookup u); [|exact at_u]. intros key diff. rewrite keep by exact diff.
unfold entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
exists base,k,sz; split; [exact initial|]. split.
- apply (fields_at_lookup final); [|exact post]. intros key diff; cbn [locals set_locals].
unfold res_var. destruct (FLOOKUP (locals s) cnt); rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
destruct (decide _); congruence.
- intros Z. eapply (empty_merkle_destination u v build_ptr (Var Local cnt) (Var Local szname) slot_expr).
+ exact (mapped_preserved _ _ _ _ G M).
+ exact (zero Z).
+ exact dest.
+ exact A.
Qed.

Definition build_cost := 92233720448254212924.
Example build_price_checked : unit_build_price = Some build_cost.
Proof. vm_compute; reflexivity. Qed.
Lemma build_cost_sound {F} : @mapped_budget F build_body build_cost.
Proof. exact (mapped_summarize merkle_map merkle_map_sound build_body build_cost build_price_checked). Qed.

Fixpoint no_loop_control (p : prog 64) : bool :=
match p with
| Dec _ _ _ q => no_loop_control q
| Seq l r | If _ l r => no_loop_control l && no_loop_control r
| Assign _ _ _ | panLang.Skip | Call (Some (None,None)) _ _ => true
| _ => false end.
Lemma no_continue {F} p : no_loop_control p = true -> forall (s t : state 64 F), evaluate (p,s) <> (Some panSem.Continue,t).
Proof.
induction p; intros C st t E; try discriminate C; rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct (eval st e) as [v|]; [|discriminate E]. destruct (bool_decide _); [|discriminate E].
destruct (evaluate (p,_)) as [[r|] u] eqn:Q; [|discriminate E]. injection E as -> _. exact (IHp C _ _ Q).
- destruct (eval st e) as [v'|]; [destruct (is_valid_value _ _ _ _)|]; discriminate E.
- apply Bool.andb_true_iff in C as [P Q]. destruct (evaluate (p1,st)) as [[r|] u] eqn:L.
+ injection E as -> ->. exact (IHp1 P _ _ L).
+ exact (IHp2 Q _ _ E).
- apply Bool.andb_true_iff in C as [P Q]. destruct (eval st e) as [[[w]|fs|nm fs]|]; try discriminate E.
destruct (negb _); [exact (IHp1 P _ _ E)|exact (IHp2 Q _ _ E)].
- destruct o as [[[dest|][handler|]]|]; try discriminate C.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|discriminate E].
destruct (lookup_code _ _ _) as [[q [ls sh]]|]; [|discriminate E].
destruct (clock st =? 0); [discriminate E|]. rewrite fix_clock_evaluate in E.
destruct (evaluate (q,_)) as [[r|] u]; try discriminate E; destruct r; try discriminate E.
destruct (negb _); discriminate E.
Qed.

Definition outer_guard : exp 64 := Cmp Lower (Var Local off) (Var Local (strlit "n")).
Lemma build_one_iteration {F} (s : state 64 F) n :
mapped s ->
(forall t, evaluate (build_body,dec_clock s) = (None,t) ->
clock t <= n+clock (snd (evaluate (build_loop,t)))) ->
clock s <= 1+build_cost+n+clock (snd (evaluate (build_loop,s))).
Proof.
intros M again. change build_loop with (While outer_guard build_body).
rewrite (evaluate_eqn (While outer_guard build_body)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval s outer_guard) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
pose proof (build_cost_sound (dec_clock s) M) as B.
destruct (evaluate (build_body,dec_clock s)) as [[r|] t] eqn:E; cbn [snd clock dec_clock set_clock] in B.
- destruct r; try (cbn [snd]; lia). exfalso; exact (no_continue build_body eq_refl _ _ E).
- specialize (again _ eq_refl). change build_loop with (While outer_guard build_body) in again. lia.
Qed.
End Qz1b.

Module Qz1c.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz17 Qz12 Qz18 Qz1a Qz19.
Import Parameters SourceSemantics.
Import Qz1b.
Lemma same_fields {F} (s : state 64 F) b k z b' k' z' :
fields s b k z -> fields s b' k' z' -> b=b' /\ k=k' /\ z=z'.
Proof. unfold fields,has_word. intros [A [B C]] [D [E G]]. rewrite A in D; rewrite B in E; rewrite C in G. injection D as <-; injection E as <-; injection G as <-. auto. Qed.
Lemma known_build_step {F} (s t : state 64 F) base k sz :
mapped s -> fields s base k sz -> evaluate (build_body,s) = (None,t) ->
fields t base (k+n2w 1)%w (word_lsl sz 2) /\ (sz=n2w 0 -> writable_base (slot_addr base k)).
Proof.
intros M H E. destruct (build_progress _ _ M E) as [b [i [z [initial done]]]].
destruct (same_fields _ _ _ _ _ _ _ H initial) as [<- [<- <-]]. exact done.
Qed.
Definition unit_cost := 1+build_cost.
Lemma slot_succ base k : slot_addr base (k+n2w 1)%w = (slot_addr base k+n2w 32)%w.
Proof. unfold slot_addr. rewrite WORD_RIGHT_ADD_DISTRIB. change (n2w 1*n2w 32 : word 64)%w with (n2w 32 : word 64). rewrite WORD_ADD_ASSOC; reflexivity. Qed.

Lemma zero_size_loop {F} (s : state 64 F) base k : mapped s -> fields s base k (n2w 0) ->
clock s <= (1+arena_rank (slot_addr base k) 32)*unit_cost + clock (snd (evaluate (build_loop,s))).
Proof.
remember (arena_rank (slot_addr base k) 32) as r eqn:R. revert s base k R.
induction r as [r IH] using (well_founded_induction N.lt_wf_0).
intros s base k -> M H. set (rank := arena_rank (slot_addr base k) 32).
replace ((1+rank)*unit_cost) with (1+build_cost+rank*unit_cost) by (unfold unit_cost; lia).
apply build_one_iteration; [exact M|]. intros t E.
destruct (known_build_step (dec_clock s) t base k (n2w 0) M H E) as [post ok].
specialize (ok eq_refl). assert (lt : arena_rank (slot_addr base (k+n2w 1)%w) 32 < rank).
{ rewrite slot_succ; apply arena_rank_decreases; [lia|exact ok]. }
pose proof (IH _ lt t _ _ eq_refl (mapped_preserved _ _ _ _ E M) post) as T.
eapply N.le_trans; [exact T|]. apply N.add_le_mono_r,N.mul_le_mono_r; lia.
Qed.

Lemma slot_max base k : 1+arena_rank (slot_addr base k) 32 <= window_budget 32.
Proof. unfold window_budget,arena_rank; apply N.add_le_mono_l,N.Div0.div_le_mono; lia. Qed.
Lemma growing_size_loop {F} fuel : forall (s : state 64 F) base k sz,
mapped s -> fields s base k sz -> word_lsl sz (2*N.of_nat fuel) = n2w 0 ->
clock s <= (N.of_nat fuel+window_budget 32)*unit_cost + clock (snd (evaluate (build_loop,s))).
Proof.
induction fuel as [|fuel IH]; intros s base k sz M H zero.
- change (word_lsl sz 0 = n2w 0) in zero. unfold word_lsl in zero. change (n2w (w2n sz*1) = n2w 0 :> word 64) in zero. rewrite N.mul_1_r,n2w_w2n in zero. subst sz.
eapply N.le_trans; [exact (zero_size_loop s base k M H)|]. apply N.add_le_mono_r,N.mul_le_mono_r,slot_max.
- rewrite Nat2N.inj_succ. replace ((N.succ (N.of_nat fuel)+window_budget 32)*unit_cost)
with (1+build_cost+((N.of_nat fuel+window_budget 32)*unit_cost)) by (unfold unit_cost; nia).
apply build_one_iteration; [exact M|]. intros t E.
destruct (known_build_step (dec_clock s) _ _ _ _ M H E) as [post ok].
apply (IH t base (k+n2w 1)%w (word_lsl sz 2)); [exact (mapped_preserved _ _ _ _ E M)|exact post|].
rewrite LSL_ADD. rewrite Nat2N.inj_succ in zero.
replace (2+2*N.of_nat fuel) with (2*N.succ (N.of_nat fuel)) by lia. exact zero.
Qed.
Definition progressive_loop_price := (1+32+window_budget 32)*unit_cost.
Theorem build_loop_cost {F} : @mapped_budget F build_loop progressive_loop_price.
Proof.
intros s M. unfold progressive_loop_price. replace ((1+32+window_budget 32)*unit_cost)
with (1+build_cost+(32+window_budget 32)*unit_cost) by (unfold unit_cost; nia).
apply build_one_iteration; [exact M|]. intros t E.
destruct (build_progress (dec_clock s) t M E) as [b [k [sz [_ [post ok]]]]].
apply (growing_size_loop 32%nat t b (k+n2w 1)%w (word_lsl sz 2)); [exact (mapped_preserved _ _ _ _ E M)|exact post|].
apply LSL_LIMIT; reflexivity.
Qed.

Import Qz13.
Definition build_prefix := [nested;nested;nested;nested;nested;nested].
Definition finish_tree := match site build_prefix progressive with Seq _ p => p | _ => panLang.Skip end.
Definition fold_path := [right_seq;left_seq].
Definition fold_loop := site fold_path finish_tree.
Definition fold_call := match fold_loop with While _ (Seq _ p) => p | _ => panLang.Skip end.
Definition fold_guard : exp 64 := Cmp NotEqual (Var Local kname) (Const (n2w 0)).
Definition fold_body := Seq (subtract_one kname) fold_call.
Lemma fold_known {F} (s : state 64 F) k : code s = guest_table -> has_word s kname k ->
clock s <= 2*w2n k+clock (snd (evaluate (fold_loop,s))).
Proof.
change fold_loop with (While fold_guard fold_body).
remember (w2n k) as n eqn:R; revert s k R. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s k -> C K. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
cbn [fold_guard eval]; rewrite K. cbn [ValWord word_cmp].
destruct (bool_decide (k=n2w 0)) eqn:Z; cbn [negb].
- change (negb (bool_decide ((n2w 0 : word 64)=n2w 0))) with false. cbn [snd]; lia.
- change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
assert (nz : 0<w2n k).
{ destruct (N.eq_dec (w2n k) 0); [|lia]. assert (k=n2w 0) by (apply word_eq_w2n; exact e).
apply (proj2 (bool_decide_spec _)) in H; congruence. }
assert (pred : w2n (k-n2w 1)%w = w2n k-1).
{ rewrite word_sub_w2n; [reflexivity|rewrite word_ls_w2n; change ((1 <=? w2n k)=true); apply N.leb_le; lia]. }
destruct (clock s =? 0) eqn:clk; [apply N.eqb_eq in clk; lia|]. apply N.eqb_neq in clk.
pose proof (startup_tree_sound 16 fold_body 1 eq_refl (dec_clock s) C) as B.
pose proof (countdown_step kname fold_call (dec_clock s) k K eq_refl) as P. fold fold_body in P.
destruct (evaluate (fold_body,dec_clock s)) as [[r|] t] eqn:R; cbn [snd clock dec_clock set_clock] in B.
+ destruct r; cbn [effect_post snd] in *; try contradiction; lia.
+ specialize (IH (w2n (k-n2w 1)%w) ltac:(rewrite pred; lia) t _ eq_refl (eq_trans (evaluate_code_invariant _ _ _ _ R) C) P).
rewrite pred in IH; lia.
Qed.
Lemma fold_unknown {F} : @mapped_budget F fold_loop (2*(dimword 64-1)).
Proof.
intros s [C D]. destruct (FLOOKUP (locals s) kname) as [[[k]|fs|nm fs]|] eqn:K.
1: pose proof (fold_known s k C K) as B; pose proof (w2n_lt k); lia.
all: change fold_loop with (While fold_guard fold_body); rewrite evaluate_eqn; cbn [evaluate_body fold_guard eval];
rewrite K; change (clock s <= 36893488147419103230+clock s); apply N.le_add_l.
Qed.
Definition finish_price := surround_price merkle_map fold_path finish_tree (2*(dimword 64-1)).
Definition progressive_price := match finish_price with Some f =>
surround_price merkle_map build_prefix progressive (progressive_loop_price+f) | None => None end.
Theorem progressive_sound {F} n : progressive_price = Some n -> @mapped_budget F progressive n.
Proof.
unfold progressive_price. destruct finish_price as [f|] eqn:Fp; [|discriminate].
intro check. eapply (surround_sound merkle_map build_prefix progressive _ _ merkle_map_sound); [|exact check].
change (site build_prefix progressive) with (Seq build_loop finish_tree).
apply mapped_seq; [exact build_loop_cost|].
exact (surround_sound merkle_map fold_path finish_tree _ _ merkle_map_sound fold_unknown Fp).
Qed.
Definition progressive_ticks := 89653940557198417289280465498.
Example progressive_price_checked : progressive_price = Some progressive_ticks.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example progressive_decl : FLOOKUP guest_table (strlit "merkleize_progressive") =
Some ([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(progressive,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Theorem progressive_callee {F} : @mapped_callee F (strlit "merkleize_progressive") progressive_ticks.
Proof. exact (checked_mapped_callee _ _ _ _ _ progressive_decl (progressive_sound _ progressive_price_checked)). Qed.
End Qz1c.

Module Qz1d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qz9.

Import Qza.
Import SourceSemantics.
Import HostMemory.
Import ffi.

Import semanticsProps.
Import Classical.

Definition entry_call : prog 64 := Call None (strlit "main") [].
Example entry_declaration : FLOOKUP guest_table (strlit "main") = Some ([],(main_body,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guestAst main_body guest_table.




Definition source_outcome (r : option (panSem.result 64)) (out : outcome) :=
match r with
| Some (panSem.FinalFFI e) => out = FFI_outcome e
| Some (panSem.Return _) => out = Success
| _ => False end.

Lemma finite_source_run input out events :
sourceBehaviour input = Terminate out events ->
exists structs s0 ticks res final,
decs_stcnames [] guestAst = Some structs /\
evaluate_decls (set_structs structs (sourceInitialState input)) guestAst = Some s0 /\
code s0 = guest_table /\
evaluate (entry_call,set_clock ticks s0) = (res,final) /\ source_outcome res out /\
events = io_events (ffi final).
Proof.
unfold sourceBehaviour,semantics_decls. destruct (decs_stcnames [] guestAst) as [ctxt|] eqn:S; [|discriminate].
destruct (evaluate_decls _ guestAst) as [s0|] eqn:D; [|discriminate]. unfold semantics.
destruct (classical_dec _); [discriminate|]. destruct (some _) as [result|] eqn:chosen; [|discriminate].
intros ->. apply targetProps.some_SOME in chosen. destruct chosen as (k & t & r & outcome & run & R & obs).
injection obs as -> ->. exists ctxt,s0,k,r,t. repeat split; try assumption; try reflexivity.
exact (evaluate_decls_functions _ _ _ D).
Qed.

(** A consumption bound for the actual initialized entry state supplies a
    single sufficient clock for every covered finite run, preserving its FFI result. *)
Theorem source_run_of_terminating_cost input out events b :
sourceBehaviour input = Terminate out events ->
(forall ctxt s0 k r t,
decs_stcnames [] guestAst = Some ctxt ->
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
evaluate (entry_call,set_clock k s0) = (r,t) -> source_outcome r out ->
k <= b+clock t) ->
exists ctxt s0 res final,
decs_stcnames [] guestAst = Some ctxt /\
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 /\
evaluate (entry_call,set_clock b s0) = (res,final) /\
source_outcome res out /\ events = io_events (ffi final).
Proof.
intros src bound. destruct (finite_source_run _ _ _ src) as (c & s & k & r & t & S & D & C & E & O & events_).
specialize (bound _ _ k _ _ S D E O).
assert (ok : r <> Some panSem.TimeOut) by (intros ->; exact O).
set (used := k-clock t).
assert (minimal : evaluate (entry_call,set_clock used s) = (r,set_clock 0 t)).
{ change (set_clock used s) with (set_clock (clock (set_clock k s) - clock t) (set_clock k s)).
apply evaluate_clock_sub; split; [rewrite E; f_equal; destruct t; reflexivity|exact ok]. }
pose proof (evaluate_add_clock_eq entry_call (set_clock used s) r (set_clock 0 t)
(b-used) (conj minimal ok)) as raised.
cbn [clock set_clock] in raised. replace (used+(b-used)) with b in raised by (unfold used; lia).
exists c,s,r,(set_clock (b-used) t). repeat split; try assumption; exact raised.
Qed.
End Qz1d.

Module Qz1e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz17 Qz1c Qz1b.
Definition hash_seed := merkle_map |+ (strlit "merkleize_progressive",progressive_ticks).
Definition hash_table := summary_pass (summary_pass (summary_pass hash_seed guestAst) guestAst) guestAst.
Theorem hash_table_sound {F} : @mapped_sound F hash_table.
Proof. apply mapped_pass,mapped_pass,mapped_pass,put_mapped; [exact merkle_map_sound|exact progressive_callee]. Qed.

Import Qz14 Qz1d.
Import SourceSemantics.
Import HostMemory.
Definition hash_ticks := 1653823436173979004044656226098739112887822828003.
Example hash_checked : let m := hash_table in
426 <= summary_coverage m /\ FLOOKUP m (strlit "htr_new_payload_request") = Some hash_ticks.
Proof. vm_compute; split; reflexivity || discriminate. Qed.
Theorem full_hash_cost {F} : @mapped_callee F (strlit "htr_new_payload_request") hash_ticks.
Proof. exact (hash_table_sound _ _ (proj2 hash_checked)). Qed.
End Qz1e.

Module Qz1f.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qz0.
Open Scope N_scope.

Import Qz1.

Import Qz2.
Import Ast.
Import string.

Import panProps.
Import Qz3 Qz5 Qz6 Qz4.

Import Qz7.
Import Qz8.


Import Qza Qz9 Qzb.
Local Opaque guest_table guestAst.



Import Qz15 Qz17 Qz1c Qz1b.
Import Qz14 Qz1d.
Import SourceSemantics.
Import HostMemory.
Import Qz1e.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Definition terminating_budget {F} (p : prog 64) n := forall (s : state 64 F) r t,
mapped s -> evaluate (p,s)=(r,t) -> r<>Some panSem.TimeOut -> clock s<=n+clock t.
Definition terminating_callee {F} f n := forall (args : list (panSem.v 64)) p ls sh,
lookup_code guest_table f args=Some (p,(ls,sh)) -> @terminating_budget F p n.
Lemma terminating_of_mapped {F} p n : @mapped_budget F p n -> @terminating_budget F p n.
Proof. intros B s r t M E _. specialize (B _ M); now rewrite E in B. Qed.

(** Re-entering the same program with unchanged data and less clock can
    only reproduce its result if the evaluation runs out of clock. *)
Lemma clock_cycle {F} p (s : state 64 F) k r t :
k < clock s -> evaluate (p,s)=(r,t) -> evaluate (p,set_clock k s)=(r,t) -> r=Some panSem.TimeOut.
Proof.
intros smaller high low. destruct (Classical_Prop.classic (r=Some panSem.TimeOut)) as [done|good]; [exact done|].
pose proof (evaluate_add_clock_eq p (set_clock k s) r t (clock s-k) (conj low good)) as extra.
cbn [clock set_clock] in extra. replace (k+(clock s-k)) with (clock s) in extra by lia.
assert (same : set_clock (clock s) (set_clock k s)=s) by (destruct s; reflexivity).
rewrite same,high in extra. injection extra as equ. apply (f_equal (@clock 64 F)) in equ; cbn [set_clock clock] in equ; lia.
Qed.
Definition double_local key := Assign Local key (Panop Mul [Var Local key;Const (n2w 2)]) : prog 64.
Lemma doubling_step {F} (s : state 64 F) key w :
has_word s key w -> evaluate (double_local key,s)=(None,set_var key (ValWord (word_lsl w 1)) s).
Proof.
intros W. rewrite evaluate_eqn; cbn [double_local evaluate_body eval extra.OPT_MMAP]. rewrite W.
rewrite WORD_MUL_LSL,(WORD_MULT_COMM (n2w (2^1)) w). change ((if is_valid_value s Local key (ValWord (w*n2w 2)%w)
then (None,set_var key (ValWord (w*n2w 2)%w) s) else (Some (@panSem.Error 64),s)) = (None,set_var key (ValWord (w*n2w 2)%w) s)).
unfold is_valid_value; cbn [lookup_kvar]; rewrite W. change (bool_decide (shape_of (ValWord (w*n2w 2)%w) = shape_of (ValWord w))) with (bool_decide (One=One)). rewrite (proj2 (bool_decide_spec _) eq_refl); reflexivity.
Qed.
Lemma update_same_local {F} (s : state 64 F) key w : has_word s key w ->
set_var key (ValWord w) s = s.
Proof.
intro W. unfold set_var. assert (same : locals s |+ (key,ValWord w) = locals s).
{ apply fmap_ext; intro x; rewrite FLOOKUP_UPDATE; destruct (decide _) as [->|diff]; [symmetry; exact W|reflexivity]. }
rewrite same. destruct s; reflexivity.
Qed.
Theorem bounded_doubling {F} g key fuel (s : state 64 F) w r t :
has_word s key w -> word_lsl w (N.of_nat fuel)=n2w 0 ->
evaluate (While g (double_local key),s)=(r,t) -> r<>Some panSem.TimeOut ->
clock s<=N.of_nat fuel+clock t.
Proof.
revert s w r t; induction fuel as [|fuel IH]; intros s w r t W limit original good.
pose proof original as E. rewrite (evaluate_eqn (While g (double_local key))) in E; cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E.
- change (word_lsl w 0=n2w 0) in limit. unfold word_lsl in limit.
change (n2w (w2n w*1)=n2w 0 :> word 64) in limit; rewrite N.mul_1_r,n2w_w2n in limit; subst w.
destruct (eval s g) as [[[u]|fs|nm fs]|]; try (injection E as <- <-; cbn [clock empty_locals set_locals]; lia).
destruct (negb _); [|injection E as <- <-; lia]. destruct (clock s =? 0) eqn:Z; [injection E as <- _; contradiction|].
apply N.eqb_neq in Z. rewrite (doubling_step (dec_clock s) key _ W) in E.
change (word_lsl (n2w 0 : word 64) 1) with (n2w 0 : word 64) in E.
rewrite (update_same_local (dec_clock s) key _ W) in E.
exfalso; apply good. apply (clock_cycle _ s (clock s-1) r t ltac:(lia) original E).
- pose proof original as E. rewrite (evaluate_eqn (While g (double_local key))) in E; cbn [evaluate_body] in E;
rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[u]|fs|nm fs]|]; try (injection E as <- <-; lia).
destruct (negb _); [|injection E as <- <-; lia]. destruct (clock s =? 0) eqn:Z; [injection E as <- _; contradiction|].
apply N.eqb_neq in Z. rewrite (doubling_step (dec_clock s) key _ W) in E.
set (next := set_var key (ValWord (word_lsl w 1)) (dec_clock s)) in E.
assert (V : has_word next key (word_lsl w 1)).
{ unfold next,has_word; cbn [set_var set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
assert (limit' : word_lsl (word_lsl w 1) (N.of_nat fuel)=n2w 0).
{ rewrite LSL_ADD; rewrite Nat2N.inj_succ in limit; replace (1+N.of_nat fuel) with (N.succ (N.of_nat fuel)) by lia; exact limit. }
specialize (IH _ _ _ _ V limit' E good); unfold next in IH; cbn [clock set_var set_locals dec_clock set_clock] in IH.
rewrite Nat2N.inj_succ; lia.
Qed.

Fixpoint doubling_fuel (fuel : nat) (w : word 64) : nat := match fuel with
| O => O | S n => if w2n w =? 0 then O else S (doubling_fuel n (word_lsl w 1)) end.
Lemma doubling_fuel_sound fuel w : word_lsl w (N.of_nat fuel)=n2w 0 ->
word_lsl w (N.of_nat (doubling_fuel fuel w))=n2w 0.
Proof.
revert w; induction fuel as [|fuel IH]; intros w limit; [exact limit|].
cbn [doubling_fuel]. destruct (N.eqb_spec (w2n w) 0).
- assert (w=n2w 0) by (apply word_eq_w2n; exact e). subst; reflexivity.
- rewrite Nat2N.inj_succ. replace (N.succ (N.of_nat (doubling_fuel fuel (word_lsl w 1))))
with (1+N.of_nat (doubling_fuel fuel (word_lsl w 1))) by lia.
rewrite <- LSL_ADD. apply IH. rewrite LSL_ADD. rewrite Nat2N.inj_succ in limit.
replace (1+N.of_nat fuel) with (N.succ (N.of_nat fuel)) by lia; exact limit.
Qed.
Definition capacity_ticks (w : word 64) := N.of_nat (doubling_fuel 64 w).
Lemma capacity_ticks_sound {F} g key (s : state 64 F) w r t : has_word s key w ->
evaluate (While g (double_local key),s)=(r,t) -> r<>Some panSem.TimeOut ->
clock s<=capacity_ticks w+clock t.
Proof.
intros W E good. apply (bounded_doubling g key _ s w r t W); [apply doubling_fuel_sound,LSL_LIMIT; reflexivity|exact E|exact good].
Qed.
Definition db_capacity := match function_body guestFn_nodedb_build with
| Dec _ _ _ (Seq loop _) => loop | _ => panLang.Skip end.
Definition db_test := match db_capacity with While g _ => g | _ => Const (n2w 0) end.
Example db_capacity_price : capacity_ticks (n2w 4) = 62.
Proof. vm_compute; reflexivity. Qed.
Theorem db_capacity_cost {F} (s : state 64 F) r t : has_word s (strlit "cap") (n2w 4) ->
evaluate (db_capacity,s)=(r,t) -> r<>Some panSem.TimeOut -> clock s <= 62+clock t.
Proof.
rewrite <- db_capacity_price. exact (capacity_ticks_sound db_test (strlit "cap") s (n2w 4) r t).
Qed.
End Qz1f.
