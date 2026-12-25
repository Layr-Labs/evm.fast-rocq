From Candidate Require Import ProofBatch0000.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.string Require string.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Stdlib Require List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz20.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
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
End Qz20.

Module Qz21.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Lemma term_seq {F} p q m n : @terminating_budget F p m -> @terminating_budget F q n ->
@terminating_budget F (Seq p q) (m+n).
Proof.
intros P Q s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
destruct (evaluate (p,s)) as [[v|] u] eqn:L.
- injection E as <- <-. specialize (P _ _ _ M L good); lia.
- specialize (P _ _ _ M L ltac:(discriminate)).
specialize (Q _ _ _ (mapped_preserved _ _ _ _ L M) E good). lia.
Qed.
Lemma term_decl {F} key sh e p n : @terminating_budget F p n -> @terminating_budget F (Dec key sh e p) n.
Proof.
intros P s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s e); [|injection E as <- <-; lia]. destruct (bool_decide _); [|injection E as <- <-; lia].
destruct (evaluate (p,_)) as [o u] eqn:L. injection E as <- <-. match type of L with evaluate (_,?entry) = _ => exact (P entry _ _ M L good) end.
Qed.
Lemma term_checked_callee {F} f params body ret n :
FLOOKUP guest_table f = Some (params,(body,ret)) -> @terminating_budget F body n ->
@terminating_callee F f n.
Proof. intros decl B args p ls sh E. unfold lookup_code in E; rewrite decl in E. destruct (_ && _)%bool;
[injection E as <- <- <-; exact B|discriminate E]. Qed.
Lemma term_bind {F} key shape f args tail m n :
@terminating_callee F f m -> @terminating_budget F tail n -> @terminating_budget F (DecCall key shape f args tail) (1+m+n).
Proof.
intros P Q s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [|injection E as <- <-; lia].
destruct res; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (tail,?u')] => destruct (evaluate (tail,u')) as [ret st] eqn:B end.
injection E as <- <-. match type of B with evaluate (_,?entry) = _ => specialize (Q entry _ _ (mapped_preserved _ _ _ _ A M) B good) end.
cbn [clock set_var set_locals] in *; lia.
Qed.
Lemma term_simple_call {F} typ f args m :
(match typ with Some (_,Some _) => False | _ => True end) ->
@terminating_callee F f m -> @terminating_budget F (Call typ f args) (1+m).
Proof.
intros plain P s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct typ as [[dest [handler|]]|]; try contradiction; destruct o as [res|]; try destruct res;
repeat match type of E with context [match ?x with _ => _ end] => destruct x end;
injection E as <- <-; try match goal with |- context [set_kvar ?kind _ _ _] => destruct kind end; cbn [clock empty_locals set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
Qed.
Lemma term_caught {F} dest tag slot handler f args m n : @terminating_callee F f m ->
@terminating_budget F handler n ->
@terminating_budget F (Call (Some (dest,Some (tag,(slot,handler)))) f args) (1+m+n).
Proof.
intros P H s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|]; [|injection E as <- <-; lia].
rewrite (proj1 M) in E. destruct (lookup_code _ _ _) as [[p [ls sh]]|] eqn:L; [|injection E as <- <-; lia].
destruct (clock s =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z. rewrite fix_clock_evaluate in E.
destruct (evaluate (p,set_locals ls (dec_clock s))) as [o u] eqn:A.
assert (callee_ok : o<>Some panSem.TimeOut) by (intros ->; injection E as <- _; contradiction).
specialize (P _ _ _ _ L (set_locals ls (dec_clock s)) _ _ M A callee_ok). cbn [clock set_locals dec_clock set_clock] in P.
destruct o as [res|]; [destruct res|]; try solve [injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
- destruct (negb _); [injection E as <- <-; lia|]. destruct dest as [[kind key]|]; [|injection E as <- <-; cbn [clock set_locals]; lia].
destruct (is_valid_value _ _ _ _); [destruct kind|]; injection E as <- <-; cbn [clock set_kvar set_var set_global upd_locals set_locals set_globals]; lia.
- destruct (bool_decide _); [|injection E as <- <-; cbn [clock empty_locals set_locals]; lia].
destruct (FLOOKUP _ _) as [shape|]; [|injection E as <- <-; lia]. destruct (_ && _)%bool; [|injection E as <- <-; lia].
match type of E with context [evaluate (handler,?u')] => specialize (H u' _ _ (mapped_preserved _ _ _ _ A M) E good) end.
cbn [clock set_var set_locals upd_locals] in H; lia.
Qed.
Lemma terminating_from_callee {F} f n : @mapped_callee F f n -> @terminating_callee F f n.
Proof. intros C vs p ls sh E; apply terminating_of_mapped; exact (C _ _ _ _ E). Qed.
End Qz21.

Module Qz22.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import List.
Import ListNotations.

(** A read-only walk is described by an index and a fixed frame.  A
    successful walk cannot revisit an index with a smaller remaining clock. *)
Section BoundedWalk.
Context {F : Type} (p : prog 64) (frame : N -> state 64 F) (size : N).
Local Definition visit i k := evaluate (p,set_clock k (frame i)).
Variable (advance : forall i k r t, i < size -> visit i k = (r,t) ->
r <> Some panSem.TimeOut ->
k <= 1+clock t \/ exists j, j < size /\ 0 < k /\ visit j (k-1) = (r,t)).

Lemma distinct_visits k i r t : i<size -> visit i k=(r,t) -> r<>Some panSem.TimeOut ->
exists path : list N, List.NoDup path /\
(forall j, List.In j path -> j<size /\ exists h, h<=k /\ visit j h=(r,t)) /\
k<=1+N.of_nat (List.length path)+clock t.
Proof.
revert i. induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros i small run good. destruct (advance i k r t small run good) as [stop|(j & fit & pos & next)].
- exists []; split; [constructor|]. split; [intros x H; inversion H|exact stop].
- destruct (IH (k-1) ltac:(lia) j fit next good) as (xs & unique & seen & cost).
exists (i::xs); split.
+ constructor; [|exact unique]. intro repeat. destruct (seen i repeat) as [_ (h & earlier & again)].
apply good. eapply (clock_cycle p (set_clock k (frame i)) h r t); [cbn; lia|exact run|exact again].
+ split.
* intros x [<-|in_xs]; [split; [exact small|exists k; split; [lia|exact run]]|].
destruct (seen x in_xs) as [fitx (h & earlier & again)]. split; [exact fitx|exists h; split; [lia|exact again]].
* cbn [List.length]; rewrite Nat2N.inj_succ; lia.
Qed.

Theorem indexed_walk_cost k i r t : i<size -> visit i k=(r,t) -> r<>Some panSem.TimeOut ->
k<=1+size+clock t.
Proof.
intros small run good. destruct (distinct_visits k i r t small run good) as (xs & unique & seen & cost).
set (all := List.map N.of_nat (List.seq 0 (N.to_nat size))).
assert (inc : List.incl xs all).
{ intros j present. destruct (seen j present) as [fit _]. unfold all.
apply List.in_map_iff; exists (N.to_nat j); split; [apply N2Nat.id|].
apply List.in_seq. lia. }
pose proof (List.NoDup_incl_length unique inc) as count.
unfold all in count; rewrite List.length_map,List.length_seq in count; lia.
Qed.
End BoundedWalk.
End Qz22.

Module Qz23.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.
Lemma mapped_from_guest {F} p n : @guest_budget F p n -> @mapped_budget F p n.
Proof. intros B s [C D]; exact (B _ C). Qed.









Definition source_overhead := 1+(742+553402322211420766820+hash_ticks+8).


Lemma declaration_domain {F} ds (s t : state 64 F) : evaluate_decls s ds = Some t -> memaddrs t = memaddrs s.
Proof. revert s t; induction ds as [|d ds IH]; intros s t E.
- injection E as <-; reflexivity.
- destruct d; rewrite evaluate_decls_cons_cases in E; repeat match type of E with context [match ?x with _ => _ end] => destruct x eqn:?; cbn beta iota zeta in E end; try discriminate E; apply IH in E; exact E.
Qed.
End Qz23.

Module Qz24.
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
Import Qz16 Qz1a Qz18 Qzb.
Definition read_address := Op Add [local_arg "a";local_arg "i"].
Definition probe (byte : bool) := if byte then LoadByte read_address else panLang.Load One read_address.
Definition compare_head byte rhs yes no := If (Cmp NotEqual (probe byte) rhs) yes no.
Lemma read_address_value {F} (s : state 64 F) v : eval s read_address = Some v ->
exists base idx, has_word s (strlit "a") base /\ has_word s (strlit "i") idx /\ v=ValWord (base+idx)%w.
Proof.
cbn [read_address local_arg eval extra.OPT_MMAP].
destruct (FLOOKUP (locals s) (strlit "a")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I; try discriminate.
intro E. change (Some (ValWord (base+(idx+n2w 0))%w) = Some v) in E. rewrite (proj1 WORD_ADD_0) in E.
injection E as <-. exists base,idx; repeat split; assumption.
Qed.
Lemma read_words_value {F} (s : state 64 F) base idx :
has_word s (strlit "a") base -> has_word s (strlit "i") idx -> eval s read_address = Some (ValWord (base+idx)%w).
Proof. intros B I. cbn [read_address local_arg eval extra.OPT_MMAP]. rewrite B,I.
change (Some (ValWord (base+(idx+n2w 0))%w) = Some (ValWord (base+idx)%w)).
now rewrite (proj1 WORD_ADD_0).
Qed.
Lemma probe_address {F} byte (s : state 64 F) v :
memaddrs s = ordinaryDomain -> eval s (probe byte) = Some v ->
exists w, eval s read_address = Some (ValWord w) /\ writable_base w.
Proof.
intros M. destruct byte; cbn [probe eval is_wf_shape];
destruct (eval s read_address) as [[[w]|fs|nm fs]|] eqn:A; try discriminate.
- unfold mem_load_byte. destruct (memory s (byte_align w)).
destruct (classical_dec _) as [D|]; [|discriminate]. intros _.
exists w; split; [reflexivity|]. apply ordinary_byte; now rewrite <- M.
- unfold mem_load; cbn [mem_load_f]. destruct (classical_dec _) as [D|]; [|discriminate].
intro E. exists w; split; [reflexivity|]. rewrite M in D. destruct (ordinary_cell _ D); unfold writable_base; lia.
Qed.

Definition read_rank {F} (s : state 64 F) d := match eval s read_address with
| Some (Val (Word w)) => arena_rank w d | _ => 0 end.
Lemma checked_read_body {F} byte rhs yes no rest d (s t : state 64 F) r :
let body := Seq (compare_head byte rhs yes no) rest in
counter_effect (strlit "a") body = Some 0 -> counter_effect (strlit "i") body = Some d ->
0<d<=32 -> memaddrs s=ordinaryDomain -> evaluate (body,s)=(r,t) ->
(r=None \/ r=Some panSem.Continue) -> r=None /\ read_rank t d < read_rank s d.
Proof.
intros body frame delta small M E active.
assert (success : exists v, eval s (probe byte) = Some v).
{ unfold body in E; rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
rewrite (evaluate_eqn (compare_head _ _ _ _)) in E; cbn [compare_head evaluate_body eval] in E.
destruct (eval s (probe byte)) as [v|] eqn:P; [eauto|].
destruct active as [->| ->]; discriminate E. }
destruct success as [v V]; destruct (probe_address _ _ _ M V) as [w [A ok]].
destruct (read_address_value _ _ A) as [base [idx [B [I eq]]]]. injection eq as ->.
pose proof (counter_effect_sound _ _ _ delta s idx I) as J. rewrite E in J.
destruct active as [->| ->]; [|contradiction]. split; [reflexivity|].
pose proof (counter_effect_sound _ _ _ frame s base B) as K. rewrite E,(proj1 WORD_ADD_0) in K.
unfold read_rank; rewrite (read_words_value _ _ _ B I),(read_words_value _ _ _ K J),WORD_ADD_ASSOC.
now apply arena_rank_decreases.
Qed.

Definition read_checked d body :=
match body with
| Seq (If (Cmp NotEqual (panLang.Load One addr) rhs) l r) q
| Seq (If (Cmp NotEqual (LoadByte addr) rhs) l r) q => addr=read_address
| _ => False end /\ counter_effect (strlit "a") body = Some 0 /\
counter_effect (strlit "i") body = Some d /\ 0<d<=32 /\ source_cost body=Some 0.
Lemma read_progress {F} body d (s t : state 64 F) r : read_checked d body ->
memaddrs s = ordinaryDomain -> evaluate (body,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) ->
r=None /\ read_rank t d < read_rank s d.
Proof.
intros [head [frame [delta [small free]]]]. destruct body; try contradiction.
destruct body1; try contradiction. destruct e; try contradiction. destruct c; try contradiction.
destruct e1; try contradiction.
- destruct s0; try contradiction. subst. exact (checked_read_body false _ _ _ _ d s t r frame delta small).
- subst. exact (checked_read_body true _ _ _ _ d s t r frame delta small).
Qed.
Theorem read_loop_window {F} g body d : read_checked d body -> @arena_budget F (While g body) (window_budget d).
Proof.
intros check s domain.
assert (cost : forall (s : state 64 F), memaddrs s=ordinaryDomain ->
clock s <= 1+read_rank s d + clock (snd (evaluate (While g body,s)))).
{ intros u. remember (read_rank u d) as n eqn:R; revert u R.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros u -> D. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval u g) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock u =? 0) eqn:clk; [apply N.eqb_eq in clk; lia|].
apply N.eqb_neq in clk. pose proof (source_cost_sound body 0 (proj2 (proj2 (proj2 (proj2 check)))) (dec_clock u)) as B.
destruct (evaluate (body,dec_clock u)) as [[r|] t] eqn:E; cbn [snd clock dec_clock set_clock] in B.
- destruct r; try (cbn [snd]; lia).
destruct (read_progress _ _ (dec_clock u) _ _ check D E (or_intror eq_refl)) as [X _]; discriminate X.
- destruct (read_progress _ _ (dec_clock u) _ _ check D E (or_introl eq_refl)) as [_ step].
change (read_rank (dec_clock u) d) with (read_rank u d) in step.
specialize (IH _ step t eq_refl (eq_trans (proj1 (evaluate_invariants _ _ _ _ E)) D)). lia. }
eapply N.le_trans; [exact (cost _ domain)|]. apply N.add_le_mono_r,N.add_le_mono_l.
unfold read_rank. destruct (eval s read_address) as [[[w]|fs|nm fs]|]; try lia. unfold arena_rank.
apply N.Div0.div_le_mono; lia.
Qed.
Fixpoint compare_tree p : option N := match p with
| Dec _ _ _ b => compare_tree b
| Seq l r => both_cost N.add (compare_tree l) (compare_tree r)
| If _ l r => both_cost N.max (compare_tree l) (compare_tree r)
| While _ body => option_map window_budget (counter_effect (strlit "i") body)
| _ => source_cost p end.
Fixpoint compare_checks (p : prog 64) : Prop := match p with
| Dec _ _ _ b => compare_checks b
| Seq l r | If _ l r => compare_checks l /\ compare_checks r
| While _ b => match counter_effect (strlit "i") b with Some d => read_checked d b | None => False end
| _ => True end.
Lemma compare_tree_sound {F} p n : compare_checks p -> compare_tree p = Some n -> @mapped_budget F p n.
Proof.
revert n; induction p; intros n checks price; cbn [compare_tree] in price;
try solve [match goal with |- mapped_budget ?p _ => intros st M; exact (source_cost_sound p _ price st) end].
- apply mapped_decl,IHp; assumption.
- destruct checks as [L R]. destruct (compare_tree p1) as [a|] eqn:A, (compare_tree p2) as [b|] eqn:B; try discriminate price.
injection price as <-. apply mapped_seq; [apply IHp1|apply IHp2]; auto.
- destruct checks as [L R]. destruct (compare_tree p1) as [a|] eqn:A, (compare_tree p2) as [b|] eqn:B; try discriminate price.
injection price as <-. apply mapped_test; [apply IHp1|apply IHp2]; auto.
- cbn [compare_checks] in checks. destruct (counter_effect _ p) as [d|] eqn:D; try discriminate price.
injection price as <-; intros s M; exact (read_loop_window e p d checks s (proj2 M)).
Qed.
Definition memeq := function_body guestFn_memeq.
Example memeq_checks : compare_checks memeq.
Proof. vm_compute; repeat split; discriminate || reflexivity. Qed.
Example memeq_price : compare_tree memeq = Some 39853227350.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example memeq_decl : FLOOKUP guest_table (strlit "memeq") =
Some ([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(memeq,One)).
Proof. vm_compute; reflexivity. Qed.
Theorem memeq_cost {F} : @mapped_callee F (strlit "memeq") 39853227350.
Proof. exact (checked_mapped_callee _ _ _ _ _ memeq_decl (compare_tree_sound _ _ memeq_checks memeq_price)). Qed.
End Qz24.

Module Qz25.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz19 Qz24 Qz16 Qzd.
Definition acts {F} key (p : prog 64) (f : word 64 -> word 64) :=
forall (s : state 64 F) w, has_word s key w -> let '(r,t) := evaluate (p,s) in effect_post key (f w) r t.
Lemma acts_checked {F} key p d : counter_effect key p=Some d ->
@acts F key p (fun w => (w+n2w d)%w).
Proof. exact (counter_effect_sound key p d). Qed.
Lemma acts_keep {F} key p : counter_effect key p=Some 0 -> @acts F key p (fun w => w).
Proof. intros C s w W. pose proof (counter_effect_sound key p _ C s w W) as H.
now rewrite (proj1 WORD_ADD_0) in H. Qed.
Lemma acts_decl {F} key name sh e p f : key<>name -> @acts F key p f ->
@acts F key (Dec name sh e p) f.
Proof.
intros diff A s w W. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s e) as [v|]; [|exact Logic.I]. destruct (bool_decide _); [|exact Logic.I].
set (entry := set_locals _ s). assert (V : has_word entry key w).
{ unfold entry,has_word; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
specialize (A entry w V). destruct (evaluate (p,entry)) as [[r|] t]; [destruct r; exact Logic.I || contradiction|].
unfold effect_post,has_word in *; cbn [locals set_locals]. rewrite FLOOKUP_pan_res_var_thm. destruct (decide _); congruence.
Qed.
Lemma acts_seq {F} key p q f h : @acts F key p f -> @acts F key q h ->
@acts F key (Seq p q) (fun w => h (f w)).
Proof.
intros P Q s w W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
specialize (P _ _ W). destruct (evaluate (p,s)) as [[r|] t]; [destruct r; exact Logic.I || contradiction|exact (Q _ _ P)].
Qed.
Lemma acts_if {F} key g p q f : @acts F key p f -> @acts F key q f -> @acts F key (If g p q) f.
Proof.
intros P Q s w W. rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval s g) as [[[u]|xs|nm xs]|]; try exact Logic.I. destruct (negb _); [exact (P _ _ W)|exact (Q _ _ W)].
Qed.
Definition diff_guard := Cmp Lower (local_arg "i") (local_arg "key_len").
Definition diff_body := scan_body guestFn_htab_first_diff.
Definition bit_guard := Cmp Less (local_arg "j") (Const (n2w 8)).
Definition bit_body := match first_loop diff_body with Some (_,p) => p | _ => panLang.Skip end.
Definition byte_diff := Op Xor [probe true; LoadByte (Op Add [local_arg "b";local_arg "i"])].
Definition branch_guard := Cmp NotEqual (local_arg "x") (Const (n2w 0)).
Definition bit_search := Dec (strlit "j") One (Const (n2w 0)) (While bit_guard bit_body).
Definition advance_byte := Assign Local (strlit "i") (increment (strlit "i") (n2w 1)).
Example diff_structure : diff_body = Dec (strlit "x") One byte_diff
(Seq (If branch_guard bit_search panLang.Skip) advance_byte).
Proof. reflexivity. Qed.
Lemma bit_no_break {F} (s t : state 64 F) : evaluate (bit_body,s)<>(Some panSem.Break,t).
Proof.
intro E. let literal := eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with literal in E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E; rewrite fix_clock_evaluate in E.
match type of E with context [evaluate (If ?g ?yes ?no,s)] => rewrite (evaluate_eqn (If g yes no)) in E;
cbn [evaluate_body] in E; destruct (eval s g) as [[[v]|xs|nm xs]|] end; try discriminate E.
destruct (negb _); [rewrite (evaluate_eqn (panLang.Return _)) in E; cbn [evaluate_body] in E;
destruct (eval s _); [destruct (_ <=? _)|]; discriminate E|].
rewrite (evaluate_eqn panLang.Skip) in E; cbn [evaluate_body] in E.
rewrite evaluate_eqn in E; cbn [evaluate_body] in E; destruct (eval s _); [destruct (is_valid_value _ _ _ _)|]; discriminate E.
Qed.
Lemma bit_framed {F} key : key<>strlit "j" -> counter_effect key bit_body=Some 0 ->
@acts F key bit_search (fun w => w).
Proof. intros diff stable; apply acts_decl; [exact diff|]. exact (loop_local_frame key bit_guard bit_body stable bit_no_break). Qed.
Lemma diff_effect {F} key f : key<>strlit "x" -> key<>strlit "j" -> counter_effect key bit_body=Some 0 ->
@acts F key advance_byte f -> @acts F key diff_body f.
Proof.
intros dx dj stable advance. rewrite diff_structure; apply acts_decl; [exact dx|].
apply (acts_seq key _ _ (fun w=>w) f); [apply acts_if; [apply bit_framed; assumption|apply acts_keep; reflexivity]|exact advance].
Qed.
Lemma bit_budget {F} : @mapped_budget F bit_search 8.
Proof.
intros s M. unfold bit_search. apply dec_word_budget with (w:=n2w 0); [reflexivity|]. cbv zeta.
set (entry := set_locals _ s).
assert (I : current_index entry (strlit "j")=0).
{ apply (index_of_word entry _ (n2w 0)); unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; reflexivity. }
pose proof (signed_literal_loop (strlit "j") (n2w 8) bit_body 1 0 eq_refl eq_refl
ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) entry ltac:(rewrite I; vm_compute; reflexivity)) as B.
rewrite I in B; exact B.
Qed.
Lemma diff_byte_budget {F} : @mapped_budget F diff_body 8.
Proof.
rewrite diff_structure; apply mapped_decl. change 8 with (N.max 8 0+0).
apply mapped_seq; [apply mapped_test; [exact bit_budget|]|]; apply mapped_from_guest,free_body; reflexivity.
Qed.
Lemma diff_byte_progress {F} (s t : state 64 F) r : memaddrs s=ordinaryDomain ->
evaluate (diff_body,s)=(r,t) -> (r=None \/ r=Some panSem.Continue) ->
r=None /\ read_rank t 1<read_rank s 1.
Proof.
intros D run active.
assert (success : exists v, eval s (probe true)=Some v).
{ rewrite diff_structure,evaluate_eqn in run; cbn [evaluate_body] in run.
change (eval s byte_diff) with (eval s (Op Xor [probe true; LoadByte (Op Add [local_arg "b";local_arg "i"])])) in run.
cbn [eval extra.OPT_MMAP] in run.
destruct (eval s (probe true)) as [v|] eqn:R; [eauto|]. destruct active as [->| ->]; discriminate run. }
destruct success as [v P]. destruct (probe_address true s v D P) as [addr [A ok]].
destruct (read_address_value _ _ A) as (base & idx & V & I & W). injection W as ->.
pose proof (diff_effect (F:=F) (strlit "a") (fun w=>w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_keep (strlit "a") advance_byte eq_refl) s base V) as K.
pose proof (diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) s idx I) as J.
rewrite run in K,J. destruct active as [->| ->]; [|contradiction]. split; [reflexivity|].
unfold read_rank. rewrite (read_words_value _ _ _ V I),(read_words_value _ _ _ K J),WORD_ADD_ASSOC.
apply arena_rank_decreases; [lia|exact ok].
Qed.

Definition diff_ticks := 9*window_budget 1.
Theorem diff_loop_budget {F} : @mapped_budget F (While diff_guard diff_body) diff_ticks.
Proof.
intros s M. assert (by_rank : forall st : state 64 F, mapped st ->
clock st<=9*(1+read_rank st 1)+clock (snd (evaluate (While diff_guard diff_body,st)))).
{ intro st. remember (read_rank st 1) as n eqn:R; revert st R. induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros st -> dom. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval st diff_guard) as [[[w]|xs|nm xs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock st =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
pose proof (diff_byte_budget (dec_clock st) dom) as B.
destruct (evaluate (diff_body,dec_clock st)) as [[o|] t] eqn:A; cbn [clock dec_clock set_clock snd] in B.
- destruct o; try solve [cbn [snd]; lia]. destruct (diff_byte_progress (dec_clock st) _ _ (proj2 dom) A (or_intror eq_refl)) as [bad _]; discriminate bad.
- destruct (diff_byte_progress (dec_clock st) _ _ (proj2 dom) A (or_introl eq_refl)) as [_ less].
change (read_rank (dec_clock st) 1) with (read_rank st 1) in less.
specialize (IH _ less t eq_refl (mapped_preserved _ _ _ _ A dom)); lia. }
eapply N.le_trans; [exact (by_rank _ M)|]. apply N.add_le_mono_r,N.mul_le_mono_l. unfold window_budget,read_rank.
destruct (eval s read_address) as [[[w]|xs|nm xs]|]; try lia. unfold arena_rank; rewrite !N.div_1_r; lia.
Qed.
Theorem first_diff_cost {F} : @mapped_budget F (function_body guestFn_htab_first_diff) diff_ticks.
Proof.
apply mapped_decl. replace diff_ticks with (diff_ticks+0) by lia.
apply mapped_seq; [exact diff_loop_budget|apply mapped_from_guest,free_body; reflexivity].
Qed.
End Qz25.

Module Qz26.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1 Qz25 Qz19.
Open Scope N_scope.

Fixpoint break_free (p:prog 64) : bool :=
match p with
| Assign _ _ _ | panLang.Skip | Store _ _ | panLang.Return _ | Raise _ _ | Call (Some (None,None)) _ _=>true
| Seq a b | If _ a b=>break_free a && break_free b
| Dec _ _ _ b | DecCall _ _ _ _ b=>break_free b
| _=>false end.
Lemma break_free_sound {F} p : break_free p=true -> forall s t:state 64 F,
evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;intros ok st t E;try discriminate ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- discriminate E.
- destruct (eval st e);[|discriminate E];destruct (bool_decide _);[|discriminate E].
destruct (evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact (IHp ok _ _ B).
- destruct (eval st e);[destruct (is_valid_value _ _ _ _)|];discriminate E.
- destruct (eval st e) as [[[w]|fs|nm fs]|],(eval st e0);try discriminate E;destruct (mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as [A B];destruct (evaluate(p1,st)) as [[r|] u] eqn:U.
+ injection E as -> ->;exact (IHp1 A _ _ U).
+ exact (IHp2 B _ _ E).
- apply Bool.andb_true_iff in ok as [A B];destruct (eval st e) as [[[w]|fs|nm fs]|];try discriminate E.
destruct (negb _);[exact (IHp1 A _ _ E)|exact (IHp2 B _ _ E)].
- destruct o as [[[dest|][handler|]]|];try discriminate ok.
destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try discriminate E;destruct (negb _);discriminate E.
- destruct (extra.OPT_MMAP _ _);[|discriminate E];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|discriminate E].
destruct (clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E];destruct (evaluate(p,_)) as [r z] eqn:B;injection E as -> _;exact (IHp ok _ _ B).
- destruct (FLOOKUP _ _),(eval st e);try discriminate E;destruct (_ && _)%bool;discriminate E.
- destruct (eval st e);[destruct (_<=?_)|];discriminate E.
Qed.

Lemma assigned_call_keeps {F} key dst fn args : key<>dst ->
@acts F key (Call (Some(Some(Local,dst),None)) fn args) (fun w=>w).
Proof.
intros diff s w W;rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[|exact Logic.I];destruct (lookup_code _ _ _) as [[b [ls sh]]|];[|exact Logic.I].
destruct (clock s=?0);[exact Logic.I|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try exact Logic.I.
destruct (negb _);[exact Logic.I|];destruct (is_valid_value _ _ _ _);[|exact Logic.I].
unfold effect_post,has_word;cbn [locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma bound_call_acts {F} key dst sh fn args p f : key<>dst -> @acts F key p f ->
@acts F key (DecCall dst sh fn args p) f.
Proof.
intros diff A s w W;rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[|exact Logic.I];destruct (lookup_code _ _ _) as [[b [ls rt]]|];[|exact Logic.I].
destruct (clock s=?0);[exact Logic.I|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] u];[destruct r|];try exact Logic.I.
destruct (_ && _)%bool;[|exact Logic.I]. set (entry:=set_var _ _ _).
assert (V:has_word entry key w) by (unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence).
specialize (A entry w V). destruct (evaluate(p,entry)) as [[r|] z];[destruct r;exact A|].
unfold effect_post,has_word in *;cbn [locals set_locals];rewrite FLOOKUP_pan_res_var_thm;destruct (decide _);congruence.
Qed.

Fixpoint nested_stride key (p:prog 64) : option N :=
match p with
| Seq a b=>match nested_stride key a,nested_stride key b with Some x,Some y=>Some(x+y)|_,_=>None end
| If _ a b=>match nested_stride key a,nested_stride key b with
| Some x,Some y=>if x=?y then Some x else None | _,_=>None end
| Dec name _ _ q | DecCall name _ _ _ q=>if decide (key=name) then None else nested_stride key q
| Call (Some(Some(Local,name),None)) _ _=>if decide (key=name) then None else Some 0
| Call (Some(None,None)) _ _=>Some 0
| Call _ _ _=>None
| While _ b=>if break_free b then match counter_effect key b with Some 0=>Some 0|_=>None end else None
| _=>counter_effect key p end.
Lemma nested_stride_sound {F} key p d : nested_stride key p=Some d ->
@acts F key p (fun w=>(w+n2w d)%w).
Proof.
revert d;induction p;intros d C;try solve [apply acts_checked;exact C].
- cbn [nested_stride] in C;destruct (decide (key=m));[discriminate C|];apply acts_decl;auto.
- cbn [nested_stride] in C;destruct (nested_stride key p1) as [n|] eqn:A,
(nested_stride key p2) as [k|] eqn:B;try discriminate C;injection C as <-.
set (f:=fun w:word 64=>(w+n2w n)%w);set (g:=fun w:word 64=>(w+n2w k)%w).
replace (fun w:word 64=>(w+n2w(n+k))%w) with (fun w=>g(f w)) by
(apply functional_extensionality;intro w;unfold f,g;rewrite <- word_add_n2w,WORD_ADD_ASSOC;reflexivity).
apply acts_seq;[apply IHp1|apply IHp2];reflexivity.
- cbn [nested_stride] in C;destruct (nested_stride key p1) as [n|],(nested_stride key p2) as [k|];try discriminate C.
destruct (N.eqb_spec n k) as [<-|];[|discriminate C];injection C as <-;apply acts_if;[apply IHp1|apply IHp2];reflexivity.
- cbn [nested_stride] in C;destruct (break_free p) eqn:B;[|discriminate C];
destruct (counter_effect key p) as [[|k]|] eqn:A;try discriminate C;injection C as <-.
replace (fun w:word 64=>(w+n2w 0)%w) with (fun w:word 64=>w) by
(apply functional_extensionality;intro;rewrite (proj1 WORD_ADD_0);reflexivity).
exact (loop_local_frame key e p A (break_free_sound p B)).
- destruct o as [[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
+ cbn [nested_stride] in C;destruct (decide (key=name));[discriminate C|].
injection C as <-. intros st w W;rewrite (proj1 WORD_ADD_0);exact (assigned_call_keeps _ _ _ _ n st w W).
+ apply acts_checked;exact C.
- cbn [nested_stride] in C;destruct (decide (key=m));[discriminate C|];apply bound_call_acts;auto.
Qed.
End Qz26.

Module Qz27.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Definition term_sound {F} (m : summary_map) :=
forall f b, FLOOKUP m f = Some b -> @terminating_callee F f b.

Theorem term_counter {F} (project : word 64 -> N) i g body limit b n
(next_index : forall w stride, project w < limit -> limit+(stride-1)<dimword 64 ->
project (w+n2w stride)%w = project w+stride)
(taken : forall (s : state 64 F) w, eval s g=Some (ValWord w) -> w<>n2w 0 ->
exists idx, has_word s i idx /\ project idx<limit) :
@terminating_budget F body b -> counter_price i limit body b=Some n -> @terminating_budget F (While g body) n.
Proof.
intros B check. unfold counter_price in check. destruct (counter_effect i body) as [stride|] eqn:D; [|discriminate check].
destruct (N.ltb_spec 0 stride); [|discriminate check]. destruct (N.ltb_spec (limit+(stride-1)) (dimword 64)); [|discriminate check].
injection check as <-. intros s r t M E good.
assert (bound : forall (s : state 64 F), mapped s -> evaluate (While g body,s)=(r,t) ->
clock s<=(1+b)*visits limit stride (ordered_index project s i)+clock t).
{ intro st. remember (visits limit stride (ordered_index project st i)) as rank eqn:R; revert st R.
induction rank as [rank IH] using (well_founded_induction N.lt_wf_0).
intros st R mapped_st run. rewrite evaluate_eqn in run; cbn [evaluate_body] in run; rewrite fix_clock_evaluate in run.
destruct (eval st g) as [[[v]|xs|nm xs]|] eqn:G; try solve [injection run as <- <-; lia].
destruct (bool_decide (v=n2w 0)) eqn:Z; cbn [negb] in run; [injection run as <- <-; lia|].
destruct (clock st =? 0) eqn:C; [apply N.eqb_eq in C; lia|]. apply N.eqb_neq in C.
destruct (taken _ _ G ltac:(intro zero; apply (proj2 (bool_decide_spec _)) in zero; congruence)) as [idx [V L]].
rewrite (ordered_index_word project _ _ _ V),visits_successor in R by assumption.
destruct (evaluate (body,dec_clock st)) as [o u] eqn:A.
assert (ok : o<>Some panSem.TimeOut) by (intros ->; injection run as <- _; contradiction).
pose proof (B (dec_clock st) o u mapped_st A ok) as cost. cbn [clock dec_clock set_clock] in cost.
pose proof (counter_effect_sound i body stride D (dec_clock st) idx V) as delta. rewrite A in delta.
destruct o as [res|]; [destruct res; cbn [effect_post] in delta; try contradiction; injection run as <- <-; nia|].
pose proof (ordered_index_word project _ _ _ delta) as J. rewrite next_index in J by assumption.
specialize (IH (visits limit stride (ordered_index project u i)) ltac:(rewrite J; lia) u eq_refl
(mapped_preserved _ _ _ _ A mapped_st) run). rewrite J in IH. nia. }
eapply N.le_trans; [exact (bound _ M E)|]. apply N.add_le_mono_r,N.mul_le_mono_l.
unfold visits; apply N.Div0.div_le_mono; lia.
Qed.

Lemma term_unsigned {F} i rhs body b n :
@terminating_budget F body b -> counter_price i (literal_limit rhs) body b=Some n ->
@terminating_budget F (While (Cmp Lower (Var Local i) rhs) body) n.
Proof.
apply (term_counter w2n).
- intros w stride lt safe. unfold word_add. rewrite !w2n_n2w.
rewrite (N.mod_small stride (dimword 64)) by lia. rewrite N.mod_small by lia; reflexivity.
- intros st w G nz. destruct (lower_true _ _ _ _ G nz) as [idx [upper [V [U L]]]].
exists idx; split; [exact V|pose proof (literal_limit_sound _ _ _ U); lia].
Qed.
Lemma term_signed {F} i rhs body b n :
@terminating_budget F body b -> counter_price i (signed_limit rhs) body b=Some n ->
@terminating_budget F (While (Cmp Less (Var Local i) rhs) body) n.
Proof.
apply (term_counter signed_index); [intros w stride lt safe; exact (signed_index_step w stride _ lt safe)|].
intros st w; apply signed_guard_taken.
Qed.
Lemma term_test {F} g l h x y : @terminating_budget F l x -> @terminating_budget F h y ->
@terminating_budget F (If g l h) (N.max x y).
Proof.
intros L H s r t M E good. rewrite evaluate_eqn in E; cbn [evaluate_body] in E.
destruct (eval s g) as [[[v]|xs|nm xs]|]; try solve [injection E as <- <-; lia].
destruct (negb _); [specialize (L _ _ _ M E good)|specialize (H _ _ _ M E good)]; lia.
Qed.
Local Opaque init_rule source_cost.
Theorem term_summarize {F} m (sound : @term_sound F m) p n :
summarize m p = Some n -> @terminating_budget F p n.
Proof.
revert p n. fix IH 1. intros p bound check. destruct p; cbn [summarize] in check.
all: match type of check with context [init_rule ?q] =>
destruct (init_rule q) as [special|] eqn:price; [injection check as <-; apply terminating_of_mapped; intros st C; exact (init_rule_sound _ _ price st (proj1 C))|] end.
all: try solve [apply terminating_of_mapped; intros s _; exact (source_cost_sound _ _ check s)].
- apply term_decl, IH; exact check.
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply term_seq; [apply IH; exact X|apply IH; exact Y].
- destruct (summarize m p1) as [x|] eqn:X; [|discriminate check].
destruct (summarize m p2) as [y|] eqn:Y; [|discriminate check].
injection check as <-; apply term_test; [apply IH; exact X|apply IH; exact Y].
- destruct e; try discriminate check. destruct c; try discriminate check;
destruct e1; try discriminate check; destruct v; try discriminate check;
destruct (summarize m p) as [b|] eqn:B; try discriminate check.
all: first [eapply term_signed|eapply term_unsigned]; [apply IH; exact B|exact check].
- destruct (FLOOKUP m m0) as [b|] eqn:B.
+ destruct o as [[dest [[tag [slot h]]|]]|].
* destruct (summarize m h) as [k|] eqn:K; [|discriminate check].
injection check as <-. apply term_caught; [exact (sound _ _ B)|].
apply IH; exact K.
* injection check as <-. apply term_simple_call; [exact Logic.I|exact (sound _ _ B)].
* injection check as <-. apply term_simple_call; [exact Logic.I|exact (sound _ _ B)].
+ destruct o as [[dest [[tag [slot h]]|]]|]; discriminate check.
- match type of check with context [FLOOKUP m ?called] => destruct (FLOOKUP m called) as [b|] eqn:B end; [|discriminate check].
destruct (summarize m p) as [k|] eqn:K; [|discriminate check]. injection check as <-.
apply term_bind; [exact (sound _ _ B)|apply IH; exact K].
Qed.

Lemma term_add {F} m f : @term_sound F m -> @term_sound F (add_summary m f).
Proof.
intro S. unfold add_summary. destruct (FLOOKUP m f); [exact S|].
destruct (FLOOKUP guest_table f) as [[params [body ret]]|] eqn:L; [|exact S].
destruct (summarize m body) eqn:B; [|exact S]. intros g price E. rewrite FLOOKUP_UPDATE in E.
destruct (decide _) as [->|other].
- injection E as <-. exact (term_checked_callee _ _ _ _ _ L (term_summarize _ S _ _ B)).
- exact (S _ _ E).
Qed.

Lemma term_pass {F} ds m : @term_sound F m -> @term_sound F (summary_pass m ds).
Proof.
revert m; induction ds as [|d ds IH]; intros m S; [exact S|].
apply IH; destruct d; try exact S. apply term_add; exact S.
Qed.

Lemma put_term {F} (m : summary_map) f n :
@term_sound F m -> @terminating_callee F f n -> @term_sound F (m |+ (f,n)).
Proof.
intros S P g k E. rewrite FLOOKUP_UPDATE in E. destruct (decide _) as [->|neq].
- injection E as <-; exact P.
- exact (S _ _ E).
Qed.
Lemma term_sound_from_mapped {F} m : @mapped_sound F m -> @term_sound F m.
Proof. intros S f b E; apply terminating_from_callee; exact (S f b E). Qed.
End Qz27.

Module Qz28.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Open Scope N_scope.

(** The rank may depend on a logical witness such as a saved stack of parser
    frames. Each iteration has a uniform charge, including its back edge. *)
Lemma ranked_while {F} g body (inv:state 64 F -> N -> Prop) charge
(step:forall s n v r u, inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate (body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
clock s<=charge+clock u /\
match r with
| None | Some panSem.Continue => exists m,m<n /\ inv u m
| _ => 0<n end) :
forall n s r t, inv s n -> evaluate (While g body,s)=(r,t) -> r<>Some TimeOut ->
clock s<=charge*n+clock t.
Proof.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros s r t I E good.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection E as <- <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb] in E;[injection E as <- <-;lia|].
destruct (clock s=?0) eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (step s n v res u I G ltac:(intro e;apply (proj2 (bool_decide_spec _)) in e;congruence) ltac:(lia) B nt) as [spent next].
destruct res as [res|];[destruct res|];try solve [injection E as <- <-;nia].
all: destruct next as (m & smaller & next);pose proof (IH _ smaller u r t next E good);nia.
Qed.
End Qz28.

Module Qz29.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Lemma unit_loop_cost {F} (project:word 64->N) key guard body limit b
(next:forall w,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit) :
nested_stride key body=Some 1 -> @terminating_budget F body b ->
@terminating_budget F (While guard body) ((1+b)*limit).
Proof.
intros stride price s r t M E good.
set (remaining:=fun st:state 64 F=>limit-ordered_index project st key).
assert (bounded:clock s<=(1+b)*remaining s+clock t).
{ eapply (ranked_while _ _ (fun st k=>mapped st /\ k=remaining st) (1+b));
[|split;[exact M|reflexivity]|exact E|exact good].
intros st k v res u [Map ->] G nz clk B nt.
destruct (taken st v G nz) as (w & W & Lt).
pose proof (price (dec_clock st) res u Map B nt) as spent.
pose proof (nested_stride_sound key body 1 stride (dec_clock st) w W) as delta;rewrite B in delta.
unfold remaining;rewrite (ordered_index_word project _ _ _ W).
split;[cbn [clock set_clock dec_clock] in spent;lia|].
destruct res as [res|];[destruct res|];try solve [lia|contradiction].
exists (limit-ordered_index project u key);rewrite (ordered_index_word project _ _ _ delta),next by exact Lt.
split;[lia|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
}
unfold remaining in bounded. eapply N.le_trans;[exact bounded|];apply N.add_le_mono_r,N.mul_le_mono_l;lia.
Qed.

Definition nested_loop_price key limit body b :=
if (limit <? dimword 64) then match nested_stride key body with Some 1=>Some ((1+b)*limit)|_=>None end else None.
Lemma price_checked key limit body b n : nested_loop_price key limit body b=Some n ->
limit<dimword 64 /\ nested_stride key body=Some 1 /\ n=(1+b)*limit.
Proof.
unfold nested_loop_price;destruct (N.ltb_spec limit (dimword 64));[|discriminate].
destruct (nested_stride _ _) as [[|[p|p|]]|];try discriminate;intros [= <-];auto.
Qed.
Lemma unit_unsigned {F} key rhs body b n : @terminating_budget F body b ->
nested_loop_price key (literal_limit rhs) body b=Some n ->
@terminating_budget F (While (Cmp Lower (Var Local key) rhs) body) n.
Proof.
intros B P;destruct (price_checked _ _ _ _ _ P) as (safe & stride & ->);apply (unit_loop_cost w2n key);try assumption.
- intros w lt;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
- intros s v G nz;destruct (lower_true _ _ _ _ G nz) as (w & upper & W & U & L).
exists w;split;[exact W|pose proof (literal_limit_sound _ _ _ U);lia].
Qed.
Lemma unit_signed {F} key rhs body b n : @terminating_budget F body b ->
nested_loop_price key (signed_limit rhs) body b=Some n ->
@terminating_budget F (While (Cmp Less (Var Local key) rhs) body) n.
Proof.
intros B P;destruct (price_checked _ _ _ _ _ P) as (safe & stride & ->);apply (unit_loop_cost signed_index key);try assumption.
- intros w L;apply (signed_index_step w 1 (signed_limit rhs) L);lia.
- intros st v;apply signed_guard_taken.
Qed.
End Qz29.

Module Qz2a.
Import Base Classical.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzc Qzf Qz1 Qz2 Qz26 Qzb Qz6 Qz29.
Open Scope N_scope.

Section Bound.
Context {F:Type}.
Variable I:state 64 F->Prop.
Hypothesis dec_inv : forall st,I st -> I (dec_clock st).
Hypothesis exec_inv : forall p st r u,I st -> evaluate(p,st)=(r,u) -> I u.
Variable charge:prog 64->N.
Lemma fine_unit_loop project key guard body limit b
(next:forall w:word 64,project w<limit -> project (w+n2w 1)%w=project w+1)
(taken:forall (s:state 64 F) v,eval s guard=Some(ValWord v) -> v<>n2w 0 ->
exists w,has_word s key w /\ project w<limit)
(stride:nested_stride key body=Some 1)
(price:forall st k,I st -> source_work charge body st=Some k -> k<=b) :
forall s k,I s -> source_work charge (While guard body) s=Some k ->
k<=charge (While guard body)+(charge (While guard body)+b)*limit.
Proof.
set (remaining:=fun st:state 64 F=>limit-ordered_index project st key).
assert (ranked:forall n s k,remaining s=n -> I s -> source_work charge (While guard body) s=Some k ->
k<=charge (While guard body)+(charge (While guard body)+b)*n).
{ induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros st k <- valid W. rewrite source_work_unfold in W;cbn [work_layer] in W.
unfold enters_loop in W. destruct (eval st guard) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection W as <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb andb] in W;[injection W as <-;lia|].
destruct (clock st=?0);cbn [negb] in W;[injection W as <-;lia|].
destruct (taken _ _ G ltac:(intro A;apply (proj2 (bool_decide_spec _)) in A;congruence)) as (w & Word & Lt).
pose proof (nested_stride_sound _ _ _ stride (dec_clock st) w Word) as delta.
destruct (evaluate(body,dec_clock st)) as [r u] eqn:E;rewrite ?E in delta.
rewrite <-source_work_unfold in W.
destruct (source_work_total charge body (dec_clock st)) as [j J];rewrite J in W.
pose proof (price _ _ (dec_inv st valid) J) as small.
assert (rank:remaining st=limit-project w) by (unfold remaining;now rewrite (ordered_index_word project _ _ _ Word)).
destruct r as [r|];[destruct r|];cbn [repeats_loop] in W;
try solve [contradiction|injection W as <-;nia].
assert (rank':remaining u=limit-(project w+1)) by (unfold remaining;rewrite (ordered_index_word project _ _ _ delta);now rewrite next).
destruct (source_work_total charge (While guard body) u) as [m M];rewrite M in W.
pose proof (IH (remaining u) ltac:(lia) u m eq_refl (exec_inv _ _ _ _ (dec_inv _ valid) E) M).
injection W as <-;nia. }
intros s k valid W. pose proof (ranked _ _ _ eq_refl valid W).
assert (remaining s<=limit) by (unfold remaining;lia);nia.
Qed.

Definition iteration_price (g:exp 64) body b :=
let price key limit:=if limit <? dimword 64 then match nested_stride key body with
| Some 1=>Some ((charge (While g body)+b)*limit) | _=>None end else None in
match g with Cmp Lower (Var Local key) rhs=>price key (literal_limit rhs)
| Cmp Less (Var Local key) rhs=>price key (signed_limit rhs) | _=>None end.
Lemma iteration_price_sound g body b extra :
iteration_price g body b=Some extra ->
(forall st k,I st -> source_work charge body st=Some k -> k<=b) ->
forall st k,I st -> source_work charge (While g body) st=Some k -> k<=charge (While g body)+extra.
Proof.
intros Q B. destruct g;try discriminate Q;destruct c;try discriminate Q;destruct g1;try discriminate Q;destruct v;try discriminate Q.
all:cbn [iteration_price] in Q;match type of Q with context [?l <? ?u] => destruct (N.ltb_spec l u) as [safe|] end;[|discriminate Q];
destruct (nested_stride _ _) as [[|[x|x|]]|] eqn:S;try discriminate Q;injection Q as <-.
- eapply (fine_unit_loop w2n);[| |exact S|exact B].
+ intros;unfold word_add;rewrite !w2n_n2w;change (1 mod dimword 64) with 1;rewrite N.mod_small;lia.
+ intros st v G nz. destruct (lower_true _ _ _ _ G nz) as (w & upper & W & U & L).
exists w;split;[exact W|pose proof (literal_limit_sound _ _ _ U);lia].
- eapply (fine_unit_loop signed_index);[| |exact S|exact B].
+ intros;apply (signed_index_step _ 1 (signed_limit g2));lia.
+ intros; eapply signed_guard_taken;eassumption.
Qed.
End Bound.
End Qz2a.

Module Qz2b.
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
Import Qz10 Qz11 Qz5 Qz0.
Import mlstring.
Import string.
Import Ast.
Import Qz3 Qzb.

Import Qz12 Qz2a.
Section Quote.
Variable charge : prog 64 -> N.
Fixpoint quote_layer (callee:mlstring -> option N) (p:prog 64) : option N :=
prefix_grade (charge p) (match p with
| Dec _ _ _ b=>quote_layer callee b
| Seq x y=>sum_grades (quote_layer callee x) (quote_layer callee y)
| If _ x y=>both_cost N.max (quote_layer callee x) (quote_layer callee y)
| While g b=>match loop_extra_price charge g b with Some n=>Some n | None=>
match quote_layer callee b with Some n=>iteration_price charge g b n | None=>None end end
| Call (Some(_,Some(_,(_,h)))) f _ | DecCall _ _ f _ h =>
sum_grades (callee f) (quote_layer callee h)
| Call _ f _=>callee f
| _=>Some 0 end).
Fixpoint guest_quote_from (seed:mlstring->option N) (depth:nat) (p:prog 64) :=
quote_layer (fun name=>match seed name with
| Some k=>Some k
| None=>match depth with
| O=>None
| Datatypes.S d=>match FLOOKUP guest_table name with
| Some(_, (b,_))=>guest_quote_from seed d b | None=>None end end end) p.
Definition guest_quote := guest_quote_from (fun _=>None).

Context {F:Type}.
Section Domain.
Variable accept : (word 64->Prop)->Prop.
Definition admissible (s:state 64 F) := code s=guest_table /\ accept (memaddrs s).
Lemma admissible_after p s r t : evaluate(p,s)=(r,t) -> admissible s -> admissible t.
Proof. intros E [C D];split;[exact (eq_trans (evaluate_code_invariant _ _ _ _ E) C)|rewrite (proj1 (evaluate_invariants _ _ _ _ E));exact D]. Qed.
Definition bounded_body p price := forall (s:state 64 F) k, admissible s ->
source_work charge p s=Some k -> k<=price.
Definition bounded_call (callee:mlstring->option N) :=
forall f args p sh price, FLOOKUP guest_table f=Some(args,(p,sh)) ->
callee f=Some price -> bounded_body p price.
Local Opaque guest_table source_work evaluate loop_extra_price iteration_price.
Lemma call_quote_bound callee (sound:bounded_call callee) (s:state 64 F) name args cont price extra :
admissible s -> callee name=Some price ->
(forall sh r t k, admissible t -> cont sh r t=Some k -> k<=extra) ->
forall n,call_work (source_work charge) s name args cont=Some n -> n<=price+extra.
Proof.
intros C Q post n W;unfold call_work in W.
destruct (OPT_MMAP _ _) as [vs|];[|injection W as <-;lia].
unfold lookup_code in W;rewrite (proj1 C) in W.
destruct (FLOOKUP guest_table name) as [[ps [b ret]]|] eqn:L;[|injection W as <-;lia].
destruct (andb _ _);[|injection W as <-;lia]. destruct (clock s=?0);[injection W as <-;lia|].
match type of W with context [evaluate (b,?entry)] => set (st:=entry) in * end.
destruct (evaluate(b,st)) as [r t] eqn:E.
destruct (source_work charge b st) as [j|] eqn:J, (cont ret r t) as [h|] eqn:H;try discriminate W.
pose proof (sound _ _ _ _ _ L Q st _ C J).
pose proof (post _ _ _ _ (admissible_after _ _ _ _ E C) H).
injection W as <-;lia.
Qed.

Lemma quote_layer_sound callee : bounded_call callee -> forall p price,
quote_layer callee p=Some price -> bounded_body p price.
Proof.
intros sound p;revert p;fix IH 1;intros p price Q st k C W.
pose proof W as original. rewrite source_work_unfold in W;destruct p;cbn [quote_layer] in Q;cbn [work_layer] in W;
try discriminate Q;try solve [rewrite Q in W;congruence || (injection W as <-;lia)].
- destruct (quote_layer callee p) as [n|] eqn:G;[|discriminate Q].
injection Q as <-. destruct (eval st e) as [v|];[destruct (bool_decide _)|];try solve [injection W as <-;lia].
rewrite <-source_work_unfold in W. destruct (source_work charge p _) as [j|] eqn:J;[|discriminate W].
pose proof (IH _ _ G (set_locals (locals st |+ (m,v)) st) _ C J);injection W as <-;lia.
- destruct (quote_layer callee p1) as [a|] eqn:A,(quote_layer callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (evaluate(p1,st)) as [[r|] t] eqn:E;rewrite <-?source_work_unfold in W;
destruct (source_work charge p1 st) as [i|] eqn:I;try discriminate W;pose proof (IH _ _ A _ _ C I).
+ injection W as <-;lia.
+ destruct (source_work charge p2 t) as [j|] eqn:J;[|discriminate W].
pose proof (IH _ _ B _ _ (admissible_after _ _ _ _ E C) J);injection W as <-;lia.
- destruct (quote_layer callee p1) as [a|] eqn:A,(quote_layer callee p2) as [b|] eqn:B;try discriminate Q.
injection Q as <-. destruct (eval st e) as [[[w]|fs|nm fs]|];try solve [injection W as <-;lia].
destruct (negb _);rewrite <-source_work_unfold in W;
match type of W with context [source_work _ ?q ?t] =>
destruct (source_work charge q t) eqn:J;[|discriminate W];
match goal with G:quote_layer callee q=Some _ |- _ =>pose proof (IH _ _ G _ _ C J) end end;
injection W as <-;lia.
- destruct (loop_extra_price charge e p) as [extra|] eqn:Qloop in Q.
+ injection Q as <-. exact (checked_loop_price _ _ _ _ st k Qloop (proj1 C) original).
+ destruct (quote_layer callee p) as [b|] eqn:child in Q;[|discriminate Q].
destruct (iteration_price charge e p b) as [extra|] eqn:P in Q;[|discriminate Q]. injection Q as <-.
eapply (iteration_price_sound admissible (fun t H=>H : admissible (dec_clock t)) (fun q t r u A E=>admissible_after _ _ _ _ E A) _ _ _ _ _ P);[exact (IH _ _ child)|exact C|exact original].
- destruct (callee m) as [a|] eqn:A;destruct o as [[dest [[tag [v h]]|]]|];try discriminate Q.
all: try (destruct (quote_layer callee h) as [b|] eqn:B;[|discriminate Q]);injection Q as <-.
all: match type of W with context [call_work _ _ _ _ ?cont] =>
destruct (call_work (source_work charge) st m l cont) as [j|] eqn:J;[|discriminate W];
injection W as <- end.
all: try solve [assert (Z:j<=a+0) by (eapply (call_quote_bound _ sound _ _ _ _ _ _ C A);[|exact J];intros ret r t z Code H;destruct r as [[]|];injection H as <-;lia);lia].
assert (j<=a+b).
{ eapply (call_quote_bound _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as [[]|];try (injection H as <-;lia).
destruct (bool_decide _);[destruct (FLOOKUP _ _);[destruct (andb _ _)|]|];try (injection H as <-;lia).
match type of H with source_work _ _ ?entry=_ => exact (IH _ _ B entry _ Code H) end. }
lia.
- destruct (callee m0) as [a|] eqn:A,(quote_layer callee p) as [b|] eqn:B;try discriminate Q.
injection Q as <-. match type of W with context [call_work _ _ _ _ ?cont] =>
destruct (call_work (source_work charge) st m0 l cont) as [j|] eqn:J;[|discriminate W] end.
assert (j<=a+b).
{ eapply (call_quote_bound _ sound _ _ _ _ _ _ C A);[|exact J].
intros ret r t z Code H;destruct r as [[]|];try (injection H as <-;lia).
destruct (andb _ _);[|injection H as <-;lia]. match type of H with source_work _ _ ?entry=_ => exact (IH _ _ B entry _ Code H) end. }
injection W as <-;lia.
Qed.
Theorem guest_quote_from_sound seed :
bounded_call seed -> forall depth p price, guest_quote_from seed depth p=Some price -> bounded_body p price.
Proof.
intros S depth;induction depth as [|d IH];intros p n;cbn [guest_quote_from];apply quote_layer_sound.
- intros f args q ret price found Q. cbn beta in Q. destruct (seed f) eqn:P in Q;[injection Q as <-;exact (S _ _ _ _ _ found P)|discriminate Q].
- intros f args q ret price found Q. cbn beta in Q. destruct (seed f) eqn:P in Q;[injection Q as <-;exact (S _ _ _ _ _ found P)|]. rewrite found in Q;exact (IH _ _ Q).
Qed.
End Domain.
Theorem guest_quote_sound depth p price :
guest_quote depth p=Some price -> forall (s:state 64 F) k,code s=guest_table ->
source_work charge p s=Some k -> k<=price.
Proof.
intros Q s k C W; exact (guest_quote_from_sound (fun _=>True) (fun _=>None) ltac:(intros f args q ret n found bad;discriminate bad) depth p price Q s k (conj C Logic.I) W).
Qed.
End Quote.
Example jumpdest_quote :
guest_quote statement_steps 1 (function_body guestFn_op_jumpdest)=Some 54.
Proof. vm_compute;reflexivity. Qed.
End Qz2b.

Module Qz2c.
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
Import Qz2b Qzb Qz5 Qz10 Qz11 Qz3 Qz1.
Import string.
Import mlstring.

Import Ast.

Definition dispatch_guard (op:word 64) (e:exp 64) : option bool :=
match e with Cmp c (Var Local x) (panLang.Const w) =>
if bool_decide (x=strlit "op") then Some(asm.word_cmp c op w) else None
| _=>None end.

Lemma dispatch_guard_sound {F} op e b (s:state 64 F) :
has_word s (strlit "op") op -> dispatch_guard op e=Some b ->
eval s e=Some(ValWord (if b then n2w 1 else n2w 0)).
Proof.
intros local G;destruct e;try discriminate G.
destruct e1;try discriminate G. destruct v;try discriminate G.
destruct e2;try discriminate G. cbn [dispatch_guard] in G.
destruct (bool_decide _) eqn:E;[|discriminate G]. apply bool_decide_spec in E;subst.
injection G as <-. cbn [eval];rewrite local;reflexivity.
Qed.

(** None in the second component denotes a path consisting entirely of
    tests and skips. A selected leaf ends control flow on every outcome. *)
Definition route := (N * option (prog 64))%type.
Definition add_prefix n (r:route) : route := (n+fst r,snd r).
Definition call_return (a b:prog 64) :=
match a,b with panLang.Call _ _ _,panLang.Return _=>true | _,_=>false end.

Fixpoint dispatch_route (op:word 64) (p:prog 64) : option route :=
match p with
| panLang.Skip=>Some(statement_steps p,None)
| panLang.Return _|Raise _ _=>Some(0,Some p)
| If e l r=>match dispatch_guard op e with
| Some b=>option_map (add_prefix (statement_steps p)) (if b then dispatch_route op l else dispatch_route op r)
| None=>None end
| Seq a b=>if call_return a b then Some(0,Some p) else
match dispatch_route op a with
| Some(n,None)=>option_map (add_prefix (statement_steps p+n)) (dispatch_route op b)
| Some(n,Some q)=>Some(statement_steps p+n,Some q)
| None=>None end
| _=>None end.

Definition route_spec {F} (p:prog 64) (s:state 64 F) (r:route) :=
match r with
| (n,None)=>evaluate(p,s)=(None,s) /\ source_work statement_steps p s=Some n
| (n,Some leaf)=>fst(evaluate(leaf,s))<>None /\ evaluate(p,s)=evaluate(leaf,s) /\
source_work statement_steps p s=prefix_grade n (source_work statement_steps leaf s)
end.

Lemma return_exits {F} e (s:state 64 F) : fst(evaluate(panLang.Return e,s))<>None.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval s e);[destruct (_<=?_)|];discriminate. Qed.
Lemma raise_exits {F} id e (s:state 64 F) : fst(evaluate(Raise id e,s))<>None.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct (FLOOKUP _ _),(eval s e);try discriminate;
destruct (andb _ _);discriminate. Qed.
Lemma call_return_exits {F} a b (s:state 64 F) : call_return a b=true -> fst(evaluate(Seq a b,s))<>None.
Proof.
destruct a,b;try discriminate;intros _;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct (evaluate _) as [[r|] u];[discriminate|apply return_exits].
Qed.

Lemma route_here {F} p (s:state 64 F) : fst(evaluate(p,s))<>None -> route_spec p s (0,Some p).
Proof.
intros exit;split;[exact exit|split;[reflexivity|]].
destruct (source_work_total statement_steps p s) as [k ->];reflexivity.
Qed.

Lemma work_seq {F} a b (s:state 64 F) :
source_work statement_steps (Seq a b) s=
prefix_grade (statement_steps (Seq a b)) (match evaluate(a,s) with
| (None,t)=>sum_grades (source_work statement_steps a s) (source_work statement_steps b t)
| _=>source_work statement_steps a s end).
Proof. rewrite source_work_unfold;cbn [work_layer];destruct (evaluate _) as [[r|] t];now rewrite <-!source_work_unfold. Qed.

Lemma route_prefixed {F} p q (s:state 64 F) r n :
route_spec q s r -> evaluate(p,s)=evaluate(q,s) ->
source_work statement_steps p s=prefix_grade n (source_work statement_steps q s) ->
route_spec p s (add_prefix n r).
Proof.
destruct r as [k [leaf|]];cbn [route_spec add_prefix fst snd];intros H E W.
- destruct H as [exit [run price]];split;[exact exit|split;[congruence|]].
destruct (source_work_total statement_steps leaf s) as [j J];rewrite W,price,J.
unfold prefix_grade;cbn [option_map];f_equal;lia.
- destruct H as [run price];split;[congruence|rewrite W,price;reflexivity].
Qed.

Theorem dispatch_route_sound {F} op p r :
dispatch_route op p=Some r -> forall s:state 64 F,has_word s (strlit "op") op -> route_spec p s r.
Proof.
revert r;induction p;intros route R st local;cbn [dispatch_route] in R;try discriminate R.
- injection R as <-;split;[rewrite evaluate_eqn;reflexivity|].
rewrite source_work_unfold;reflexivity.
- destruct (call_return p1 p2) eqn:leaf;[injection R as <-;apply route_here,call_return_exits,leaf|].
destruct (dispatch_route op p1) as [[n [q|]]|] eqn:A;try discriminate R.
+ injection R as <-. change (route_spec (Seq p1 p2) st (add_prefix (statement_steps (Seq p1 p2)) (n,Some q))).
specialize (IHp1 _ eq_refl st local). pose proof IHp1 as [exit [same W]].
apply (route_prefixed _ p1);[exact IHp1| |].
* rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,same.
destruct (evaluate (q,st)) as [[res|] u];[reflexivity|contradiction].
* rewrite work_seq,same. destruct (evaluate (q,st)) as [[res|] u];[reflexivity|contradiction].
+ destruct (dispatch_route op p2) as [rest|] eqn:B;[|discriminate R].
injection R as <-. destruct (IHp1 _ eq_refl st local) as [pass work].
apply (route_prefixed _ p2);[exact (IHp2 _ eq_refl st local)| |].
* rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];now rewrite fix_clock_evaluate,pass.
* rewrite work_seq,pass,work. destruct (source_work_total statement_steps p2 st) as [j ->].
change (Some(statement_steps (Seq p1 p2)+(n+j))=Some((statement_steps (Seq p1 p2)+n)+j));now rewrite N.add_assoc.
- destruct (dispatch_guard op e) as [b|] eqn:G;[|discriminate R].
pose proof (dispatch_guard_sound _ _ _ _ local G) as guard.
destruct b;match type of R with context [dispatch_route op ?p] =>
destruct (dispatch_route op p) as [rest|] eqn:A;[|discriminate R];
injection R as <-;apply (route_prefixed _ p);
[first [exact (IHp1 _ eq_refl st local)|exact (IHp2 _ eq_refl st local)]|
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body];rewrite guard;reflexivity|
rewrite (source_work_unfold _ (If _ _ _));cbn [work_layer];rewrite guard;rewrite (source_work_unfold _ p);reflexivity] end.
- injection R as <-;apply route_here,raise_exits.
- injection R as <-;apply route_here,return_exits.
Qed.

Definition dispatcher := function_body guestFn_op_dispatch.
Definition dispatch_price op depth :=
match dispatch_route (n2w op) dispatcher with
| Some(n,Some p)=>prefix_grade n (guest_quote statement_steps depth p)
| _=>None end.

Local Opaque dispatcher guest_table.
Theorem dispatch_price_sound {F} op depth price (s:state 64 F) k :
dispatch_price op depth=Some price -> code s=guest_table -> has_word s (strlit "op") (n2w op) ->
source_work statement_steps dispatcher s=Some k -> k<=price.
Proof.
intros P C local W. unfold dispatch_price in P. destruct (dispatch_route (n2w op) dispatcher) as [[n [p|]]|] eqn:R in P;try discriminate P.
destruct (guest_quote statement_steps depth p) as [q|] eqn:Q in P;[|discriminate P].
injection P as <-. destruct (dispatch_route_sound _ _ _ R s local) as [_ [_ H]].
destruct (source_work_total statement_steps p s) as [j J].
pose proof (guest_quote_sound _ _ _ _ Q s _ C J). rewrite J in H;rewrite H in W;injection W as <-;lia.
Qed.

Example jumpdest_dispatch_price : dispatch_price 91 2=Some 217.
Proof. vm_compute;reflexivity. Qed.
Example stop_dispatch_price : dispatch_price 0 2=Some 43.
Proof. vm_compute;reflexivity. Qed.

Definition dispatcher_leaf (p:prog 64) :=
match p with Seq (panLang.Call _ _ _) (panLang.Return _) | Raise _ _=>true | _=>false end.
Definition route_ceiling limit opcode :=
match dispatch_route (n2w (N.of_nat opcode)) dispatcher with
| Some(n,Some p)=>dispatcher_leaf p && (n<=?limit)
| _=>false end.
Definition opcode_bytes := List.seq 0 256.
Example checked_dispatch_routes : List.forallb (route_ceiling 183) opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2c.

Module Qz2d.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Definition cursor_guard key : exp 64 := Cmp NotEqual (Var Local key) (Const (n2w 0)).
Definition leaf_body := match function_body guestFn_htab_find_leaf with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ b) _))) => b
| _ => panLang.Skip end.
Definition leaf_loop := While (cursor_guard (strlit "n")) leaf_body.

Lemma restore_after_assignment {F} tmp key value new (s : state 64 F) : tmp<>key ->
let inner := set_var key new (set_var tmp value s) in
set_locals (res_var (locals inner) (tmp,FLOOKUP (locals s) tmp)) inner = set_var key new s.
Proof.
intros different. cbv zeta.
assert (M : forall lc, res_var ((lc |+ (tmp,value)) |+ (key,new)) (tmp,FLOOKUP lc tmp) = lc |+ (key,new)).
{ intro lc. apply fmap_eq_flookup; intro x. rewrite FLOOKUP_pan_res_var_thm.
repeat rewrite FLOOKUP_UPDATE. repeat destruct (decide _); congruence. }
cbn [set_var upd_locals locals set_locals]; rewrite M; destruct s; reflexivity.
Qed.

Definition cursor_result {F} key (s : state 64 F) r t := clock t=clock s /\
(repeats_loop r=true -> exists v, t=set_var key v s).

Lemma cursor_assignment {F} key e (s : state 64 F) r t :
evaluate (Assign Local key e,s)=(r,t) -> cursor_result key s r t.
Proof.
rewrite evaluate_eqn; cbn [evaluate_body]; destruct (eval s e) as [v|]; [destruct (is_valid_value _ _ _ _)|];
intros E; injection E as <- <-; split; try reflexivity; try discriminate; eauto.
Qed.
Lemma cursor_choice {F} key g l h (s : state 64 F) r t :
evaluate (If g (Assign Local key l) (Assign Local key h),s)=(r,t) -> cursor_result key s r t.
Proof.
rewrite evaluate_eqn; cbn [evaluate_body]. destruct (eval s g) as [[[w]|fs|nm fs]|]; try solve
[intros E; injection E as <- <-; split; [reflexivity|discriminate]].
destruct (negb _); apply cursor_assignment.
Qed.
Lemma leaf_body_effect {F} (s : state 64 F) r t : evaluate (leaf_body,s)=(r,t) ->
cursor_result (strlit "n") s r t.
Proof.
unfold leaf_body,function_body,guestFn_htab_find_leaf; cbn [panLang.body].
rewrite evaluate_eqn; cbn [evaluate_body].
match goal with |- context [match eval s ?e with _ => _ end] => destruct (eval s e) as [v|] end;
[|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
destruct (bool_decide _); [|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
match goal with |- context [evaluate (Seq ?first ?second,?st)] =>
set (inner := st); destruct (evaluate (Seq first second,inner)) as [o u] eqn:S end.
intros E; injection E as <- <-. rewrite evaluate_eqn in S; cbn [evaluate_body] in S; rewrite fix_clock_evaluate in S.
match type of S with context [evaluate (If ?g panLang.Break panLang.Skip,inner)] =>
rewrite (evaluate_eqn (If g panLang.Break panLang.Skip)) in S; cbn [evaluate_body] in S;
destruct (eval inner g) as [[[w]|xs|nm xs]|] end;
try solve [injection S as <- <-; split; [reflexivity|discriminate]].
destruct (negb _).
- rewrite evaluate_eqn in S; cbn [evaluate_body] in S; injection S as <- <-; split; [reflexivity|discriminate].
- rewrite (evaluate_eqn panLang.Skip) in S; cbn [evaluate_body] in S.
apply cursor_choice in S. destruct S as [C U]; split; [exact C|]. intro repeat.
destruct (U repeat) as [new ->]. exists new. apply restore_after_assignment; discriminate.
Qed.

Lemma bad_cursor {F} key b (s : state 64 F) :
(forall w, FLOOKUP (locals s) key <> Some (ValWord w)) ->
evaluate (While (cursor_guard key) b,s)=(Some panSem.Error,s).
Proof.
intro bad. rewrite evaluate_eqn; cbn [evaluate_body cursor_guard eval lookup_kvar].
destruct (FLOOKUP (locals s) key) as [[[w]|xs|nm xs]|] eqn:L; try reflexivity.
exfalso; exact (bad w eq_refl).
Qed.

Lemma cursor_advance {F} key b
(effect : forall (s : state 64 F) r t, evaluate (b,s)=(r,t) -> cursor_result key s r t)
(s : state 64 F) r t : evaluate (While (cursor_guard key) b,s)=(r,t) ->
clock s<=1+clock t \/ exists w, 0<clock s /\
evaluate (While (cursor_guard key) b,set_var key (ValWord w) (dec_clock s))=(r,t).
Proof.
intro run. rewrite evaluate_eqn in run; cbn [evaluate_body] in run.
destruct (eval s (cursor_guard key)) as [[[v]|fs|nm fs]|]; try (injection run as <- <-; left; lia).
destruct (negb _); [|injection run as <- <-; left; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; left; lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate in run. destruct (evaluate (b,dec_clock s)) as [o u] eqn:A.
destruct (effect _ _ _ A) as [saved update]. cbn [clock dec_clock set_clock] in saved.
destruct (repeats_loop o) eqn:again.
2: { destruct o as [res|]; [destruct res|]; try discriminate again; injection run as <- <-; left; lia. }
assert (next : evaluate (While (cursor_guard key) b,u)=(r,t)).
{ destruct o as [res|]; [destruct res|]; try discriminate again; exact run. }
destruct (update eq_refl) as [val U]. destruct val as [[w]|xs|nm xs].
1: right; exists w; split; [lia|subst u; exact next].
all: subst u; rewrite bad_cursor in next;
[injection next as <- <-; left; lia|intros w H; cbn [set_var locals set_locals] in H; rewrite FLOOKUP_UPDATE in H; destruct (decide _) in H; unfold ValWord in H; congruence].
Qed.

Theorem cursor_walk_cost {F} key b
(effect : forall (s : state 64 F) r t, evaluate (b,s)=(r,t) -> cursor_result key s r t)
: @terminating_budget F (While (cursor_guard key) b) (1+dimword 64).
Proof.
intros s r t _ run good.
destruct (FLOOKUP (locals s) key) as [[[w]|xs|nm xs]|] eqn:L.
2-4: rewrite bad_cursor in run; [injection run as <- <-; lia|intros w H; unfold ValWord in H; congruence].
set (frame := fun i : N => set_var key (ValWord (n2w i)) s).
assert (adv : forall i k r' t', i<dimword 64 -> evaluate (While (cursor_guard key) b,set_clock k (frame i))=(r',t') ->
r'<>Some panSem.TimeOut -> k<=1+clock t' \/ exists j, j<dimword 64 /\ 0<k /\ evaluate (While (cursor_guard key) b,set_clock (k-1) (frame j))=(r',t')).
{ intros i k o u _ E _.
destruct (cursor_advance _ _ effect _ _ _ E) as [ex|(new & pos & next)]; [left; exact ex|].
right. exists (w2n new); split; [apply w2n_lt|]. split; [exact pos|].
unfold frame; rewrite n2w_w2n. unfold frame in next.
unfold set_var in next; cbn [dec_clock set_clock clock set_locals locals] in next. rewrite FUPDATE_EQ in next. exact next. }
eapply (indexed_walk_cost (While (cursor_guard key) b) frame (dimword 64) adv (clock s) (w2n w));
[apply w2n_lt| |exact good].
change (evaluate (While (cursor_guard key) b,set_clock (clock s) (frame (w2n w)))=(r,t)).
unfold frame. rewrite n2w_w2n,(update_same_local s key w L).
replace (set_clock (clock s) s) with s by (destruct s; reflexivity); exact run.
Qed.
Definition leaf_ticks := 1+dimword 64.
Theorem leaf_budget {F} : @terminating_budget F (function_body guestFn_htab_find_leaf) leaf_ticks.
Proof.
apply term_decl,term_decl,term_decl. replace leaf_ticks with (leaf_ticks+0) by lia.
apply term_seq; [exact (cursor_walk_cost _ _ leaf_body_effect)|].
apply terminating_of_mapped,mapped_from_guest,free_body; reflexivity.
Qed.
End Qz2d.

Module Qz2e.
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
Import Qz16 Qz1a Qz18.
Import Qz1b Qz1c.
Definition load_kind byte (e : exp 64) := if byte : bool then LoadByte e else panLang.Load One e.
Lemma out_of_range_load {F} byte (s : state 64 F) addr w :
memaddrs s=ordinaryDomain -> eval s addr=Some (ValWord w) -> ~writable_base w ->
eval s (load_kind byte addr)=None.
Proof.
intros D A outside. destruct byte; cbn [load_kind eval is_wf_shape]; rewrite A; cbn [ValWord].
- unfold mem_load_byte; destruct (memory s (byte_align w)); destruct (classical_dec (pred_set.IN (byte_align w) (memaddrs s))) as [inside|];
[exfalso; apply outside,ordinary_byte; now rewrite <- D|reflexivity].
- unfold mem_load; cbn [mem_load_f]. destruct (classical_dec (pred_set.IN w (memaddrs s))) as [inside|]; [|reflexivity].
exfalso; apply outside; rewrite D in inside; destruct (ordinary_cell _ inside); unfold writable_base; lia.
Qed.
Lemma failed_operand {F} (s : state 64 F) op xs e :
In e xs -> eval s e=None -> eval s (Op op xs)=None.
Proof.
intros member fail. assert (M : extra.OPT_MMAP (eval s) xs = None).
{ induction xs as [|x xs IH]; [contradiction|]. destruct member as [<-|member].
- cbn [extra.OPT_MMAP]; now rewrite fail.
- cbn [extra.OPT_MMAP]; rewrite (IH member); destruct (eval s x); reflexivity. }
cbn [eval]; rewrite M; reflexivity.
Qed.
Lemma store_before_fault {F} (s : state 64 F) dst rhs rest :
eval s rhs=None -> evaluate (Seq (Store dst rhs) rest,s)=(Some panSem.Error,s).
Proof.
intro bad. rewrite (evaluate_eqn (Seq _ _)); cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Store _ _)); cbn [evaluate_body]; rewrite bad.
destruct (eval s dst) as [[[w]|fs|nm fs]|]; reflexivity.
Qed.
Definition absorb := function_body guestFn_keccak_absorb_block.
Definition absorb_parts := match absorb with Dec _ _ _ (Seq (If g (While _ x) (While _ y)) finish)
=> (g,x,y,finish) | _ => (Const (n2w 0),panLang.Skip,panLang.Skip,panLang.Skip) end.
Definition absorb_test := fst (fst (fst absorb_parts)).
Definition aligned_step := snd (fst (fst absorb_parts)).
Definition unaligned_step := snd (fst absorb_parts).
Definition absorb_end := snd absorb_parts.
Definition block_ptr : exp 64 := Op Add [local_arg "blk";local_arg "i"].
Definition absorb_guard : exp 64 := Cmp Less (local_arg "i") (Const (n2w 136)).
Lemma indexed_pointer {F} (s : state 64 F) nm x i :
has_word s (strlit nm) x -> has_word s (strlit "i") i ->
eval s (Op Add [local_arg nm;local_arg "i"]) = Some (ValWord (x+i)%w).
Proof.
intros X I. cbn [eval local_arg extra.OPT_MMAP]. rewrite X,I.
change (Some (ValWord (x+(i+n2w 0))%w)=Some (ValWord (x+i)%w)).
now rewrite (proj1 WORD_ADD_0).
Qed.
Lemma first_absorb_fails {F} (s : state 64 F) w :
memaddrs s=ordinaryDomain -> has_word s (strlit "blk") w -> has_word s (strlit "i") (n2w 0) ->
~writable_base w -> evaluate (aligned_step,s)=(Some panSem.Error,s) /\
evaluate (unaligned_step,s)=(Some panSem.Error,s).
Proof.
intros D B I bad. pose proof (indexed_pointer s "blk" _ _ B I) as A. rewrite (proj1 WORD_ADD_0) in A.
split; apply store_before_fault.
- eapply failed_operand with (e:=panLang.Load One block_ptr); [cbn [In]; auto|].
exact (out_of_range_load false s _ w D A bad).
- match goal with |- eval _ (Op _ [_;?right]) = None => eapply failed_operand with (e:=right) end; [cbn [In]; auto|].
eapply failed_operand with (e:=LoadByte block_ptr); [cbn [In]; auto|]. exact (out_of_range_load true s _ w D A bad).
Qed.
Lemma first_iteration_fails {F} (s : state 64 F) body : has_word s (strlit "i") (n2w 0) ->
evaluate (body,dec_clock s)=(Some panSem.Error,dec_clock s) -> fails s (While absorb_guard body).
Proof.
intros I B. unfold fails. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
assert (G : eval s absorb_guard = Some (ValWord (n2w 1))) by (cbn [absorb_guard local_arg eval]; rewrite I; reflexivity).
rewrite G. change (negb (bool_decide ((n2w 1 : word 64)=n2w 0))) with true.
destruct (clock s =? 0); [exact Logic.I|]. rewrite B; exact Logic.I.
Qed.
Theorem absorb_requires_input {F} (s : state 64 F) w : memaddrs s=ordinaryDomain ->
has_word s (strlit "blk") w -> ~writable_base w -> fails s absorb.
Proof.
intros D B bad. change absorb with (Dec (strlit "i") One (Const (n2w 0))
(Seq (If absorb_test (While absorb_guard aligned_step) (While absorb_guard unaligned_step)) absorb_end)).
unfold fails; rewrite evaluate_eqn; cbn [evaluate_body eval]; destruct (bool_decide _); [|exact Logic.I].
set (entry := set_locals _ s). assert (I : has_word entry (strlit "i") (n2w 0)) by reflexivity.
assert (V : has_word entry (strlit "blk") w) by (unfold has_word,entry; cbn [locals set_locals]; rewrite FLOOKUP_UPDATE; exact B).
destruct (first_absorb_fails (dec_clock entry) w D V I bad) as [X Y].
assert (failed_if : fails entry (If absorb_test (While absorb_guard aligned_step) (While absorb_guard unaligned_step))).
{ unfold fails; rewrite evaluate_eqn; cbn [evaluate_body].
destruct (eval entry absorb_test) as [[[b]|fs|nm fs]|]; try exact Logic.I.
destruct (negb _); [exact (first_iteration_fails entry _ I X)|exact (first_iteration_fails entry _ I Y)]. }
pose proof (fail_sequence _ absorb_end entry failed_if) as fail. unfold fails in fail.
destruct (evaluate (Seq _ absorb_end,entry)) as [[r|] t]; [destruct r|]; exact Logic.I || contradiction.
Qed.

Lemma absorb_call_pointer {F} (s t : state 64 F) stp addr w : mapped s ->
eval s addr=Some (ValWord w) ->
evaluate (discard "keccak_absorb_block" [stp;addr],s)=(None,t) -> writable_base w.
Proof.
intros M V E. destruct (Classical_Prop.classic (writable_base w)) as [ok|bad]; [exact ok|exfalso].
unfold discard in E; rewrite evaluate_eqn in E; cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite V in E; destruct (eval s stp); try discriminate E. cbn [option.OPTION_BIND] in E.
unfold lookup_code in E. rewrite (proj1 M),absorption_lookup in E.
destruct (_ && _)%bool; [|discriminate E]. destruct (clock s =? 0); [discriminate E|].
rewrite fix_clock_evaluate in E. match type of E with context [evaluate (absorption,?entry)] =>
pose proof (absorb_requires_input entry w (proj2 M) eq_refl bad) as failed_call; unfold fails in failed_call;
change absorb with absorption in failed_call; destruct (evaluate (absorption,entry)) as [[r|] st];
[destruct r|]; discriminate E || contradiction end.
Qed.
End Qz2e.

Module Qz2f.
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
Import Qz16 Qz1a Qz18.
Import Qz1b Qz1c.
Import Qz2e.
Definition hash_ptr : exp 64 := Op Add [local_arg "p";local_arg "i"].
Definition hash_step := snd (fst hash_parts).
Definition hash_rank {F} (s : state 64 F) := match eval s hash_ptr with
| Some (Val (Word w)) => arena_rank w 136 | _ => 0 end.
Lemma hash_rank_succ w : writable_base w ->
arena_rank (w+n2w 136)%w 136 < arena_rank w 136.
Proof.
intro H; unfold writable_base in H. unfold arena_rank,word_add; rewrite w2n_n2w.
change (w2n (n2w 136 : word 64)) with 136. rewrite N.mod_small by (change (w2n w+136<18446744073709551616); change (2701131776<=w2n w<33806089704) in H; lia).
rewrite !N.max_r by lia. destruct (N.leb_spec (w2n w+136) heapEnd).
- replace (heapEnd-w2n w+(136-1)) with ((heapEnd-(w2n w+136)+(136-1))+1*136) by lia. rewrite N.div_add by lia; lia.
- replace (heapEnd-(w2n w+136)) with 0 by lia. change (0 < (heapEnd-w2n w+135)/136). apply N.div_str_pos; lia.
Qed.
Lemma hash_step_progress {F} (s t : state 64 F) : mapped s -> evaluate (hash_step,s)=(None,t) ->
hash_rank t < hash_rank s.
Proof.
intros M E.
change hash_step with (Seq (discard "keccak_absorb_block" [local_arg "stp";hash_ptr])
(Assign Local (strlit "i") (increment (strlit "i") (n2w 136)))) in E.
destruct (seq_done _ _ _ _ E) as [u [call next]].
destruct (discard_done _ _ _ _ call) as [_ [vs args]]; cbn [extra.OPT_MMAP] in args.
destruct (eval s (local_arg "stp")), (eval s hash_ptr) as [actual|] eqn:ptr; try discriminate args.
cbn [hash_ptr local_arg eval extra.OPT_MMAP] in ptr.
destruct (FLOOKUP (locals s) (strlit "p")) as [[[base]|fs|nm fs]|] eqn:B,
(FLOOKUP (locals s) (strlit "i")) as [[[idx]|gs|nm' gs]|] eqn:I; try discriminate ptr.
pose proof (indexed_pointer s "p" base idx B I) as A.
pose proof (absorb_call_pointer s u (local_arg "stp") hash_ptr _ M A call) as ok.
pose proof (counter_effect_sound (strlit "p") hash_step 0 eq_refl s base B) as K.
pose proof (counter_effect_sound (strlit "i") hash_step 136 eq_refl s idx I) as S.
change (evaluate (hash_step,s)=(None,t)) in E. rewrite E,(proj1 WORD_ADD_0) in K; rewrite E in S.
unfold hash_rank,hash_ptr; rewrite A,(indexed_pointer _ _ _ _ K S),WORD_ADD_ASSOC. apply hash_rank_succ; exact ok.
Qed.
Definition hash_window := 44*window_budget 136.
Theorem full_blocks_window {F} : @mapped_budget F full_block_loop hash_window.
Proof.
intros s M. assert (bound : forall t : state 64 F, mapped t ->
clock t <= (1+hash_rank t)*44+clock (snd (evaluate (full_block_loop,t)))).
{ intro t. remember (hash_rank t) as n eqn:R; revert t R.
induction n as [n IH] using (well_founded_induction N.lt_wf_0).
intros t -> T. unfold full_block_loop; fold hash_step. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
destruct (eval t _) as [[[w]|fs|nm fs]|]; try (cbn [snd]; lia).
destruct (negb _); [|cbn [snd]; lia]. destruct (clock t =? 0) eqn:Z; [apply N.eqb_eq in Z; lia|]. apply N.eqb_neq in Z.
pose proof (startup_tree_sound 32 hash_step 43 eq_refl (dec_clock t) (proj1 T)) as B.
destruct (evaluate (hash_step,dec_clock t)) as [[r|] u] eqn:E; cbn [snd clock dec_clock set_clock] in B.
- destruct r; try (cbn [snd]; lia). exfalso; exact (no_continue hash_step eq_refl _ _ E).
- pose proof (hash_step_progress (dec_clock t) u T E) as progress. change (hash_rank (dec_clock t)) with (hash_rank t) in progress.
specialize (IH _ progress u eq_refl (mapped_preserved _ _ _ _ E T)).
unfold full_block_loop in IH; fold hash_step in IH. lia. }
eapply N.le_trans; [exact (bound _ M)|]. apply N.add_le_mono_r. unfold hash_window; rewrite (N.mul_comm 44 (window_budget 136)).
apply N.mul_le_mono_r. unfold window_budget; apply N.add_le_mono_l. unfold hash_rank.
destruct (eval s hash_ptr) as [[[w]|fs|nm fs]|]; try lia; unfold arena_rank; apply N.Div0.div_le_mono; lia.
Qed.

Import Qz19.
Definition keccak_path := [nested;right_seq;nested;left_seq].
Example actual_hash_site : site keccak_path hash_body = full_block_loop.
Proof. reflexivity. Qed.
Definition keccak_price := surround_price memory_table keccak_path hash_body hash_window.
Example keccak_checked : keccak_price = Some 49916596231.
Proof. vm_compute; reflexivity. Qed.
Local Transparent guest_table guestAst.
Example keccak_decl : FLOOKUP guest_table (strlit "keccak256") =
Some ([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst memory_table hash_body.
Theorem keccak_callee {F} : @mapped_callee F (strlit "keccak256") 49916596231.
Proof.
eapply checked_mapped_callee; [exact keccak_decl|]. eapply (surround_sound memory_table keccak_path hash_body hash_window _ memory_table_sound).
- rewrite actual_hash_site. exact full_blocks_window.
- exact keccak_checked.
Qed.
End Qz2f.

Module Qz30.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz1f Qz2f Qz24.
Definition block_seed := hash_table |+ (strlit "keccak256",49916596231) |+ (strlit "memeq",39853227350).
Definition block_table := summary_pass (summary_pass (summary_pass block_seed guestAst) guestAst) guestAst.
Theorem block_table_sound {F} : @mapped_sound F block_table.
Proof. apply mapped_pass,mapped_pass,mapped_pass,put_mapped; [apply put_mapped; [exact hash_table_sound|exact keccak_callee]|exact memeq_cost]. Qed.
End Qz30.

Module Qz31.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.









Definition db_tail := match function_body guestFn_nodedb_build with
| Dec _ _ _ (Seq _ tail) => tail | _ => panLang.Skip end.
Lemma db_with_tail {F} n : @terminating_budget F db_tail n ->
@terminating_budget F (function_body guestFn_nodedb_build) (62+n).
Proof.
intros tail s r t M E good.
change (evaluate (Dec (strlit "cap") One (Const (n2w 4)) (Seq db_capacity db_tail),s)=(r,t)) in E.
rewrite evaluate_eqn in E; cbn [evaluate_body eval] in E.
set (start := set_locals (locals s |+ (strlit "cap",ValWord (n2w 4))) s).
assert (V : has_word start (strlit "cap") (n2w 4)).
{ unfold has_word,start; cbn [set_locals locals]; rewrite FLOOKUP_UPDATE; destruct (decide _); congruence. }
destruct (bool_decide _) in E; [|injection E as <- <-; lia].
change ((let '(o,u) := evaluate (Seq db_capacity db_tail,start) in (o,set_locals (res_var (locals u) (strlit "cap", FLOOKUP (locals s) (strlit "cap"))) u))=(r,t)) in E.
destruct (evaluate (Seq db_capacity db_tail,start)) as [o u] eqn:A. injection E as <- <-.
rewrite evaluate_eqn in A; cbn [evaluate_body] in A; rewrite fix_clock_evaluate in A.
destruct (evaluate (db_capacity,start)) as [[v|] a] eqn:L.
- injection A as <- <-. pose proof (db_capacity_cost start _ _ V L good) as B.
cbn [clock set_locals] in *; unfold start in B; cbn [clock set_locals] in B; lia.
- pose proof (db_capacity_cost start _ _ V L ltac:(discriminate)) as B.
specialize (tail a _ _ (mapped_preserved _ _ _ _ L M) A good).
unfold start in B; cbn [clock set_locals] in *; lia.
Qed.
End Qz31.

Module Qz32.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz2d Qz19.

Definition insert_path := [nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;left_seq].
Definition insert_loop := site insert_path (function_body guestFn_htab_set).
Definition insert_body := match insert_loop with While _ b => b | _ => panLang.Skip end.
Example insert_shape : insert_loop=While (cursor_guard (strlit "n")) insert_body.
Proof. reflexivity. Qed.

Definition pair_result {F} cursor parent old (s : state 64 F) r t :=
clock t=clock s /\ (repeats_loop r=true -> exists new,
t=set_var cursor new (set_var parent (ValWord old) s)).

Lemma restore_after_two {F} tmp parent key v a b (s : state 64 F) :
tmp<>parent -> tmp<>key ->
let inner := set_var key b (set_var parent a (set_var tmp v s)) in
set_locals (res_var (locals inner) (tmp,FLOOKUP (locals s) tmp)) inner =
set_var key b (set_var parent a s).
Proof.
intros d1 d2; cbv zeta.
assert (M : forall lc, res_var (((lc |+ (tmp,v)) |+ (parent,a)) |+ (key,b)) (tmp,FLOOKUP lc tmp) =
(lc |+ (parent,a)) |+ (key,b)).
{ intro lc; apply fmap_eq_flookup; intro x. rewrite FLOOKUP_pan_res_var_thm.
repeat rewrite FLOOKUP_UPDATE; repeat destruct (decide _); congruence. }
cbn [set_var upd_locals locals set_locals]; rewrite M; destruct s; reflexivity.
Qed.

Lemma remember_choice {F} cursor parent g l h (s : state 64 F) r t old : has_word s cursor old ->
evaluate (Seq (Assign Local parent (Var Local cursor)) (If g (Assign Local cursor l) (Assign Local cursor h)),s)=(r,t) ->
pair_result cursor parent old s r t.
Proof.
intro W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (Assign _ _ _)); cbn [evaluate_body eval]; rewrite W.
destruct (is_valid_value _ _ _ _); [|intro E; injection E as <- <-; split; [reflexivity|discriminate]].
intro E. exact (cursor_choice _ _ _ _ _ _ _ E).
Qed.

Lemma insert_effect {F} (s : state 64 F) r t old : has_word s (strlit "n") old ->
evaluate (insert_body,s)=(r,t) -> pair_result (strlit "n") (strlit "p") old s r t.
Proof.
intro W. let literal := eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal.
rewrite evaluate_eqn; cbn [evaluate_body].
match goal with |- context [match eval s ?e with _ => _ end] => destruct (eval s e) as [v|] end;
[|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
destruct (bool_decide _); [|intros E; injection E as <- <-; split; [reflexivity|discriminate]].
match goal with |- context [evaluate (Seq ?first ?second,?st)] =>
set (inner := st); destruct (evaluate (Seq first second,inner)) as [o u] eqn:S end.
intros E; injection E as <- <-. rewrite evaluate_eqn in S; cbn [evaluate_body] in S; rewrite fix_clock_evaluate in S.
match type of S with context [evaluate (If ?g panLang.Break panLang.Skip,inner)] =>
rewrite (evaluate_eqn (If g panLang.Break panLang.Skip)) in S; cbn [evaluate_body] in S;
destruct (eval inner g) as [[[w]|xs|nm xs]|] end;
try solve [injection S as <- <-; split; [reflexivity|discriminate]].
destruct (negb _).
- rewrite evaluate_eqn in S; cbn [evaluate_body] in S; injection S as <- <-; split; [reflexivity|discriminate].
- rewrite (evaluate_eqn panLang.Skip) in S; cbn [evaluate_body] in S.
assert (I : has_word inner (strlit "n") old).
{ unfold has_word,inner; cbn [set_locals locals]; rewrite FLOOKUP_UPDATE; exact W. }
apply (remember_choice _ _ _ _ _ _ _ _ old I) in S. destruct S as [C U]; split; [exact C|].
intro repeat; destruct (U repeat) as [new ->]. exists new. apply restore_after_two; discriminate.
Qed.
Lemma pair_advance {F} key parent b
(effect : forall (s : state 64 F) r t old, has_word s key old -> evaluate (b,s)=(r,t) -> pair_result key parent old s r t)
(s : state 64 F) r t : evaluate (While (cursor_guard key) b,s)=(r,t) ->
clock s<=1+clock t \/ exists old w, 0<clock s /\
evaluate (While (cursor_guard key) b,set_var key (ValWord w) (set_var parent (ValWord old) (dec_clock s)))=(r,t).
Proof.
intro run. destruct (FLOOKUP (locals s) key) as [[[old]|xs|nm xs]|] eqn:W.
2-4: rewrite bad_cursor in run; [injection run as <- <-; left; lia|intros w H; unfold ValWord in H; congruence].
rewrite evaluate_eqn in run; cbn [evaluate_body] in run.
destruct (eval s (cursor_guard key)) as [[[v]|fs|nm fs]|]; try (injection run as <- <-; left; lia).
destruct (negb _); [|injection run as <- <-; left; lia].
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C; left; lia|]. apply N.eqb_neq in C.
rewrite fix_clock_evaluate in run. destruct (evaluate (b,dec_clock s)) as [o u] eqn:A.
destruct (effect (dec_clock s) _ _ old W A) as [saved update]. cbn [clock dec_clock set_clock] in saved.
destruct (repeats_loop o) eqn:again.
2: { destruct o as [res|]; [destruct res|]; try discriminate again; injection run as <- <-; left; lia. }
assert (next : evaluate (While (cursor_guard key) b,u)=(r,t)).
{ destruct o as [res|]; [destruct res|]; try discriminate again; exact run. }
destruct (update eq_refl) as [val U]. destruct val as [[w]|xs|nm xs].
1: right; exists old,w; split; [lia|subst u; exact next].
all: subst u; rewrite bad_cursor in next;
[injection next as <- <-; left; lia|intros w H; cbn [set_var locals set_locals] in H; rewrite FLOOKUP_UPDATE in H; destruct (decide _) in H; unfold ValWord in H; congruence].
Qed.


Definition word_pair (a b : word 64) := w2n b + w2n a*dimword 64.
Definition pair_size := dimword 64*dimword 64.
Lemma pair_range a b : word_pair a b < pair_size.
Proof. unfold word_pair,pair_size. pose proof (w2n_lt a); pose proof (w2n_lt b); nia. Qed.
Lemma pair_high a b : n2w (word_pair a b / dimword 64)=a.
Proof.
unfold word_pair. rewrite N.div_add by discriminate.
rewrite N.div_small by apply w2n_lt. cbn [N.add]; apply n2w_w2n.
Qed.
Lemma pair_low a b : n2w (word_pair a b mod dimword 64)=b.
Proof. unfold word_pair. rewrite N.Div0.mod_add,N.mod_small by apply w2n_lt. apply n2w_w2n. Qed.
Definition assign_pair {F} key parent a b (s : state 64 F) := set_var key b (set_var parent a s).
Lemma pair_shadow {F} key parent a b c d k (s : state 64 F) :
assign_pair key parent c d (dec_clock (set_clock k (assign_pair key parent a b s))) =
set_clock (k-1) (assign_pair key parent c d s).
Proof.
assert (M : forall lc, (((lc |+ (parent,a)) |+ (key,b)) |+ (parent,c)) |+ (key,d) =
(lc |+ (parent,c)) |+ (key,d)).
{ intro lc; apply fmap_eq_flookup; intro x. repeat rewrite FLOOKUP_UPDATE.
repeat destruct (decide _); congruence. }
unfold assign_pair,set_var.
destruct s; cbn [panSem.locals set_locals dec_clock set_clock panSem.clock]; unfold set_clock,set_locals; cbn; rewrite M; reflexivity.
Qed.
Definition insert_ticks := 2+pair_size.
Theorem insert_loop_budget {F} : @terminating_budget F insert_loop insert_ticks.
Proof.
rewrite insert_shape. intros s r t _ run good.
set (walk := While (cursor_guard (strlit "n")) insert_body).
set (frame := fun i => assign_pair (strlit "n") (strlit "p")
(ValWord (n2w (i/dimword 64))) (ValWord (n2w (i mod dimword 64))) s).
assert (decode : forall a b, frame (word_pair a b)=assign_pair (strlit "n") (strlit "p") (ValWord a) (ValWord b) s).
{ intros a b; unfold frame; now rewrite pair_high,pair_low. }
assert (adv : forall i k o u, i<pair_size -> evaluate (walk,set_clock k (frame i))=(o,u) ->
o<>Some panSem.TimeOut -> k<=1+clock u \/ exists j, j<pair_size /\ 0<k /\ evaluate (walk,set_clock (k-1) (frame j))=(o,u)).
{ intros i k o u _ E _. destruct (pair_advance _ _ _ insert_effect _ _ _ E) as [stop|(old & new & pos & next)].
- left; exact stop.
- right; exists (word_pair old new); split; [apply pair_range|]. split; [exact pos|].
rewrite decode. fold walk in next. change (evaluate (walk,assign_pair (strlit "n") (strlit "p") (ValWord old) (ValWord new) (dec_clock (set_clock k (frame i))))=(o,u)) in next.
unfold frame in next; rewrite pair_shadow in next; exact next. }
destruct (pair_advance _ _ _ insert_effect _ _ _ run) as [stop|(old & new & pos & next)].
- unfold insert_ticks; lia.
- fold walk in next. change (evaluate (walk,set_clock (clock s-1) (assign_pair (strlit "n") (strlit "p") (ValWord old) (ValWord new) s))=(r,t)) in next.
rewrite <- decode in next. pose proof (indexed_walk_cost walk frame pair_size adv (clock s-1) (word_pair old new)
r t (pair_range old new) next good) as bound. unfold insert_ticks; lia.
Qed.
Example insert_prices : statement_steps insert_loop=4 /\ block_bound statement_steps insert_body=Some 42.
Proof. vm_compute; split; reflexivity. Qed.
Theorem insert_loop_steps {F} (s : state 64 F) r t : mapped s -> evaluate (insert_loop,s)=(r,t) ->
r<>Some panSem.TimeOut ->
exists k, loop_work statement_steps (cursor_guard (strlit "n")) insert_body s k /\ k<=4+46*insert_ticks.
Proof.
intros M E good. destruct (loop_work_bound statement_steps (cursor_guard (strlit "n")) insert_body 42
(proj2 insert_prices) s) as [k [work B]]. rewrite <- insert_shape in B.
rewrite (proj1 insert_prices),E in B. cbn [snd] in B. pose proof (insert_loop_budget s r t M E good).
exists k; split; [exact work|lia].
Qed.
End Qz32.

Module Qz33.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Local Transparent guest_table guestAst.
Example leaf_decl : FLOOKUP guest_table (strlit "htab_find_leaf") =
Some ([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One)).
Proof. vm_compute; reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition lookup_seed := block_table |+ (strlit "htab_find_leaf",leaf_ticks).
Definition lookup_table := summary_pass (summary_pass lookup_seed guestAst) guestAst.
Lemma lookup_table_sound {F} : @term_sound F lookup_table.
Proof.
apply term_pass,term_pass,put_term; [apply term_sound_from_mapped,block_table_sound|].
eapply term_checked_callee; [exact leaf_decl|exact leaf_budget].
Qed.
End Qz33.

Module Qz34.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Lemma term_surround {F} m path p n b : @term_sound F m ->
@terminating_budget F (site path p) n -> surround_price m path p n = Some b -> @terminating_budget F p b.
Proof.
intros S. revert p b. induction path as [|edge path IH]; intros p b core check.
- injection check as <-. exact core.
- destruct edge; destruct p; cbn [surround_price] in check; try discriminate check; cbn [site] in core.
+ apply term_decl; exact (IH _ _ core check).
+ match type of check with context [FLOOKUP m ?name] => destruct (FLOOKUP m name) as [c|] eqn:L end; [|discriminate check].
destruct (surround_price m path p n) as [k|] eqn:Q; [|discriminate check].
injection check as <-. apply term_bind; [exact (S _ _ L)|exact (IH _ _ core Q)].
+ destruct (surround_price m path p1 n) as [k|] eqn:Q; [|discriminate check].
destruct (summarize m p2) as [c|] eqn:A; [|discriminate check].
injection check as <-. apply term_seq; [exact (IH _ _ core Q)|exact (term_summarize _ S _ _ A)].
+ destruct (summarize m p1) as [c|] eqn:A; [|discriminate check].
destruct (surround_price m path p2 n) as [k|] eqn:Q; [|discriminate check].
injection check as <-. apply term_seq; [exact (term_summarize _ S _ _ A)|exact (IH _ _ core Q)].
Qed.

Local Transparent guest_table guestAst.
Example database_declarations :
FLOOKUP guest_table (strlit "htab_first_diff")=Some ([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(function_body guestFn_htab_first_diff,One)) /\
FLOOKUP guest_table (strlit "htab_set")=Some ([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)) /\
FLOOKUP guest_table (strlit "nodedb_build")=Some ([(strlit "slice_arr",One);(strlit "n",One)],(function_body guestFn_nodedb_build,One)).
Proof. vm_compute; repeat split; reflexivity. Qed.
Local Opaque guest_table guestAst.
Definition diff_table := lookup_table |+ (strlit "htab_first_diff",diff_ticks).
Lemma diff_table_sound {F} : @term_sound F diff_table.
Proof.
apply put_term; [exact lookup_table_sound|].
eapply term_checked_callee; [exact (proj1 database_declarations)|].
apply terminating_of_mapped,first_diff_cost.
Qed.
Definition insertion_price := surround_price diff_table insert_path (function_body guestFn_htab_set) insert_ticks.
Definition database_price := match insertion_price with None => None | Some b =>
option_map (N.add 62) (summarize (diff_table |+ (strlit "htab_set",b)) db_tail) end.

Definition htab_set_ticks := 340282366920938463481821352263661112686.
Definition nodedb_ticks := 6277101735386680763835789438114479303120512280952185905875.
Example db_prices_checked : insertion_price=Some htab_set_ticks /\ database_price=Some nodedb_ticks.
Proof. vm_compute; split; reflexivity. Qed.
Theorem htab_set_budget {F} : @terminating_callee F (strlit "htab_set") htab_set_ticks.
Proof.
eapply term_checked_callee; [exact (proj1 (proj2 database_declarations))|].
exact (term_surround diff_table insert_path _ _ _ diff_table_sound insert_loop_budget (proj1 db_prices_checked)).
Qed.
Definition insert_table := diff_table |+ (strlit "htab_set",htab_set_ticks).
Lemma insert_table_sound {F} : @term_sound F insert_table.
Proof. apply put_term; [exact diff_table_sound|exact htab_set_budget]. Qed.

Theorem database_budget {F} : @terminating_callee F (strlit "nodedb_build") nodedb_ticks.
Proof.
eapply term_checked_callee; [exact (proj2 (proj2 database_declarations))|].
pose proof (proj2 db_prices_checked) as check. unfold database_price in check.
rewrite (proj1 db_prices_checked) in check. fold insert_table in check.
destruct (summarize insert_table db_tail) as [n|] eqn:calc; [|discriminate check].
injection check as <-. apply db_with_tail. exact (term_summarize insert_table insert_table_sound _ _ calc).
Qed.
Definition database_seed := insert_table |+ (strlit "nodedb_build",nodedb_ticks).
Lemma database_seed_sound {F} : @term_sound F database_seed.
Proof. apply put_term; [exact insert_table_sound|exact database_budget]. Qed.
End Qz34.

Module Qz35.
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



Import Qz13.
Definition shift_byte i := Assign Local i (panLang.Shift ast.Lsr (Var Local i) (Const (n2w 8))) : prog 64.
Lemma shift_byte_step {F} i rest (s : state 64 F) w :
has_word s i w -> counter_effect i rest = Some 0 ->
let '(r,t) := evaluate (Seq (shift_byte i) rest,s) in effect_post i (word_lsr w 8) r t.
Proof.
intros V K. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
rewrite (evaluate_eqn (shift_byte i)). cbn [shift_byte evaluate_body].
assert (A : eval s (panLang.Shift ast.Lsr (Var Local i) (Const (n2w 8))) = Some (ValWord (word_lsr w 8))).
{ cbn [eval extra.OPT_MMAP]. rewrite V. reflexivity. }
rewrite A.
destruct (is_valid_value s Local i (ValWord (word_lsr w 8))) eqn:valid; [|exact Logic.I].
match goal with |- context [evaluate (rest,?entry)] =>
assert (D : has_word entry i (word_lsr w 8)) by (unfold has_word; cbn [set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE; destruct (decide _); congruence);
pose proof (counter_effect_sound i rest 0 K entry (word_lsr w 8) D) as T;
destruct (evaluate (rest,entry)); rewrite (proj1 WORD_ADD_0) in T; exact T end.
Qed.

Definition unsigned_guard i := Cmp Lower (Const (n2w 0)) (Var Local i) : exp 64.
Theorem unsigned_countdown_cost {F} i rest ticks (K : counter_effect i rest = Some 0)
(cost : source_cost (Seq (subtract_one i) rest) = Some ticks) :
forall (s : state 64 F) w, has_word s i w ->
clock s <= (1+ticks)*w2n w +
clock (snd (evaluate (While (unsigned_guard i) (Seq (subtract_one i) rest),s))).
Proof.
intros s w. remember (w2n w) as k eqn:R. revert s w R.
induction k as [k IH] using (well_founded_induction N.lt_wf_0).
intros s w -> W. rewrite evaluate_eqn; cbn [evaluate_body]; rewrite fix_clock_evaluate.
cbn [unsigned_guard eval]. rewrite W. cbn [ValWord word_cmp]. rewrite word_lo_w2n.
change (w2n (n2w 0:word 64)) with 0.
destruct (0 <? w2n w) eqn:cmp; [change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true|change (negb (bool_decide ((n2w 0:word 64)=n2w 0))) with false;cbn[snd];lia].
apply N.ltb_lt in cmp.
destruct (clock s =? 0) eqn:C; [apply N.eqb_eq in C;lia|]. apply N.eqb_neq in C.
assert (pred : w2n (w-n2w 1)%w = w2n w-1).
{ rewrite word_sub_w2n; [reflexivity|rewrite word_ls_w2n; change ((1 <=? w2n w) = true); apply N.leb_le; lia]. }
pose proof (countdown_step i rest (dec_clock s) w W K) as step.
pose proof (source_cost_sound _ _ cost (dec_clock s)) as B.
destruct (evaluate (Seq (subtract_one i) rest, dec_clock s)) as [[r|] t] eqn:E.
- destruct r; cbn [effect_post clock dec_clock set_clock snd] in *; try contradiction; nia.
- specialize (IH (w2n (w-n2w 1)%w) ltac:(rewrite pred; lia) t (w-n2w 1)%w eq_refl step).
cbn [clock dec_clock set_clock snd] in *; rewrite pred in IH; nia.
Qed.


Definition nonzero_guard i := Cmp NotEqual (Var Local i) (Const (n2w 0)) : exp 64.
Lemma shift_loop_bound {F} i rest (keep:counter_effect i rest=Some 0)
(free:source_cost (Seq (shift_byte i) rest)=Some 0) fuel :
forall (s:state 64 F) w, has_word s i w -> w2n w < 256^fuel ->
clock s <= fuel + clock(snd(evaluate(While (nonzero_guard i) (Seq (shift_byte i) rest),s))).
Proof.
induction fuel as [n IH] using (well_founded_induction N.lt_wf_0).
intros s w W small. rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
cbn [nonzero_guard eval];rewrite W;cbn [ValWord word_cmp].
destruct (bool_decide (w=n2w 0)) eqn:Z;cbn [negb].
- change (negb (bool_decide ((n2w 0:word 64)=n2w 0))) with false;cbn [snd];lia.
- change (negb (bool_decide ((n2w 1:word 64)=n2w 0))) with true.
assert (nz:0<w2n w).
{ destruct (N.eq_dec (w2n w) 0);[|lia]. assert (w=n2w 0) by (apply word_eq_w2n;exact e).
apply (proj2 (bool_decide_spec _)) in H;congruence. }
assert (pos:n<>0) by (intros ->;cbn in small;lia).
assert (shr:w2n (word_lsr w 8)<256^(n-1)).
{ rewrite w2n_lsr. apply N.div_lt_upper_bound;[discriminate|]. change (w2n w<256*256^(n-1)).
rewrite <- N.pow_succ_r' ; replace (N.succ (n-1)) with n by lia;exact small. }
destruct (clock s=?0) eqn:clk;[apply N.eqb_eq in clk;lia|]. apply N.eqb_neq in clk.
pose proof (shift_byte_step i rest (dec_clock s) w W keep) as P.
pose proof (source_cost_sound _ _ free (dec_clock s)) as B.
destruct (evaluate(Seq (shift_byte i) rest,dec_clock s)) as [[r|] u] eqn:E.
+ destruct r;cbn [effect_post snd clock dec_clock set_clock] in *;try contradiction;lia.
+ specialize (IH (n-1) ltac:(lia) u (word_lsr w 8) P shr).
cbn [snd clock dec_clock set_clock] in *;lia.
Qed.
End Qz35.

Module Qz36.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz35.
Definition be_tail (d:decl 64) : prog 64 :=
match function_body d with Dec _ _ _ (Seq (While _ (Seq _ tail)) _) =>tail | _=>panLang.Skip end.
Definition be_len_loop := While (nonzero_guard (strlit "v"))
(Seq (shift_byte (strlit "v")) (be_tail guestFn_rlp_be_len)).
Definition be_put_loop := While (unsigned_guard (strlit "i"))
(Seq (subtract_one (strlit "i")) (be_tail guestFn_rlp_put_be)).
Lemma be_len_cost {F} : @guest_budget F be_len_loop 8.
Proof.
intros s _. destruct (FLOOKUP (locals s) (strlit "v")) as [[[w]|xs|nm xs]|] eqn:W.
1: exact (shift_loop_bound (strlit "v") (be_tail guestFn_rlp_be_len) eq_refl eq_refl 8 s w W (w2n_lt w)).
all: unfold be_len_loop;rewrite evaluate_eqn;cbn [evaluate_body nonzero_guard eval];rewrite W;cbn [snd];lia.
Qed.
Lemma be_put_cost {F} : @guest_budget F be_put_loop (dimword 64-1).
Proof.
intros s _. destruct (FLOOKUP (locals s) (strlit "i")) as [[[w]|xs|nm xs]|] eqn:W.
1: { pose proof (unsigned_countdown_cost (strlit "i") (be_tail guestFn_rlp_put_be) 0 eq_refl eq_refl s w W).
pose proof (w2n_lt w). unfold be_put_loop;lia. }
all: unfold be_put_loop;rewrite evaluate_eqn;cbn [evaluate_body unsigned_guard eval];rewrite W;change (clock s<=dimword 64-1+clock s);apply N.le_add_l.
Qed.
Definition byte_seed:= database_seed |+ (strlit "rlp_be_len",8) |+ (strlit "rlp_put_be",dimword 64-1).
Lemma byte_seed_sound {F} : @term_sound F byte_seed.
Proof.
apply put_term;[apply put_term;[apply database_seed_sound|]|].
- eapply (term_checked_callee _ [(strlit "v",One)] (function_body guestFn_rlp_be_len) One).
+ vm_compute;reflexivity.
+ apply terminating_of_mapped;intros s M. refine (declaration_budget _ _ _ _ _ _ s (proj1 M)).
change (@guest_budget F (Seq be_len_loop (panLang.Return (Var Local (strlit "n")))) 8).
change 8 with (8+0). apply sequence_budget;[apply be_len_cost|apply free_body;reflexivity].
- eapply (term_checked_callee _ [(strlit "dst",One);(strlit "v",One);(strlit "n",One)] (function_body guestFn_rlp_put_be) One).
+ vm_compute;reflexivity.
+ apply terminating_of_mapped;intros s M. refine (declaration_budget _ _ _ _ _ _ s (proj1 M)).
change (@guest_budget F (Seq be_put_loop (panLang.Return (Const(n2w 0)))) (dimword 64-1)).
rewrite <- (N.add_0_r (dimword 64-1)). apply sequence_budget;[apply be_put_cost|apply free_body;reflexivity].
Qed.
End Qz36.

Module Qz37.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz36.
Definition header_dependencies := List.map strlit ["rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"rlp_put_u256";"encode_header";"header_hash"].
Definition header_costs := fold_left add_summary header_dependencies byte_seed.
Lemma header_costs_sound {F} : @term_sound F header_costs.
Proof.
unfold header_costs. generalize (@byte_seed_sound F). generalize byte_seed.
induction header_dependencies as [|f fs IH]; intros table sound;cbn [fold_left]; [exact sound|apply IH,term_add,sound].
Qed.
End Qz37.

Module Qz38.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1 Qz2 Qzb Qz18 Qz20 Qz27 Qz21 Qz26 Qz28.
Open Scope N_scope.

Import Qz29 Qz5.
Fixpoint nested_quote m (p:prog 64) :=
match summarize m p with Some b=>Some b | None=>
match p with
| Seq a b=>both_cost N.add (nested_quote m a) (nested_quote m b)
| If _ a b=>both_cost N.max (nested_quote m a) (nested_quote m b)
| Dec _ _ _ b=>nested_quote m b
| DecCall _ _ f _ b | Call (Some (_,Some(_,(_,b)))) f _=>
both_cost (fun c n=>1+c+n) (FLOOKUP m f) (nested_quote m b)
| While (Cmp Less (Var Local key) rhs) b=>
match nested_quote m b with Some n=>nested_loop_price key (signed_limit rhs) b n|None=>None end
| While (Cmp Lower (Var Local key) rhs) b=>
match nested_quote m b with Some n=>nested_loop_price key (literal_limit rhs) b n|None=>None end
| _=>None end end.
Local Opaque summarize.
Theorem nested_quote_sound {F} m (sound:@term_sound F m) p n :
nested_quote m p=Some n -> @terminating_budget F p n.
Proof.
revert p n;fix IH 1;intros p n P;destruct p;cbn [nested_quote] in P.
all:match type of P with context [summarize ?tbl ?p]=>destruct (summarize tbl p) eqn:C;
[injection P as <-;exact (term_summarize _ sound _ _ C)|] end;try discriminate P.
- apply term_decl,IH,P.
- destruct (nested_quote m p1) as [a|] eqn:A,(nested_quote m p2) as [b|] eqn:B;try discriminate P.
injection P as <-;apply term_seq;apply IH;assumption || reflexivity.
- destruct (nested_quote m p1) as [a|] eqn:A,(nested_quote m p2) as [b|] eqn:B;try discriminate P.
injection P as <-;apply term_test;apply IH;assumption || reflexivity.
- destruct e;try discriminate P;destruct c;try discriminate P;destruct e1;try discriminate P;destruct v;try discriminate P.
all:destruct (nested_quote m p) as [b|] eqn:B;[|discriminate P];first [eapply unit_signed|eapply unit_unsigned];[apply IH;exact B|exact P].
- destruct o as [[dest [[tag [key h]]|]]|];try discriminate P.
destruct (FLOOKUP m m0) as [b|] eqn:K,(nested_quote m h) as [a|] eqn:A;try discriminate P.
injection P as <-;apply term_caught;[exact (sound _ _ K)|apply IH;exact A].
- match type of P with context [FLOOKUP ?tbl ?f]=>destruct (FLOOKUP tbl f) as [b|] eqn:K end;destruct (nested_quote m p) as [a|] eqn:A;try discriminate P.
injection P as <-;apply term_bind;[exact (sound _ _ K)|apply IH;exact A].
Qed.

Definition add_nested m f :=
match FLOOKUP m f with Some _=>m | None=>
match FLOOKUP guest_table f with
| Some (_, (p,_))=>match nested_quote m p with Some n=>m |+ (f,n)|None=>m end
| None=>m end end.
Lemma add_nested_sound {F} m f : @term_sound F m -> @term_sound F (add_nested m f).
Proof.
intros S;unfold add_nested;destruct (FLOOKUP m f);[exact S|].
destruct (FLOOKUP guest_table f) as [[args [p sh]]|] eqn:L;[|exact S].
destruct (nested_quote m p) eqn:P;[|exact S];apply put_term;[exact S|].
exact (term_checked_callee _ _ _ _ _ L (nested_quote_sound _ S _ _ P)).
Qed.
End Qz38.

Module Qz39.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.

(** A successfully decoded item occupies a nonempty prefix of the remaining input. *)
Definition fits_item (remaining header payload : word 64) :=
0 < w2n header + w2n payload /\ w2n header + w2n payload <= w2n remaining.

Lemma single_byte_fits (remaining:word 64) : remaining <> n2w 0 ->
fits_item remaining (n2w 0) (n2w 1).
Proof.
intro nz;unfold fits_item. change (0<1 /\ 1<=w2n remaining).
destruct (w2n remaining) eqn:E;[exfalso;apply nz;rewrite <-(n2w_w2n remaining),E;reflexivity|lia].
Qed.
Lemma long_item_fits (remaining width payload:word 64) :
remaining <> n2w 0 ->
w2n width <= w2n (remaining-n2w 1)%w ->
w2n payload <= w2n (remaining-n2w 1-width)%w ->
fits_item remaining (n2w 1+width)%w payload.
Proof.
intros nz Hwidth Hpayload. pose proof (single_byte_fits remaining nz) as H.
change (0<1 /\ 1<=w2n remaining) in H.
assert (D:w2n (remaining-n2w 1)%w=w2n remaining-1).
{ rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact (proj2 H)]. }
rewrite word_sub_w2n in Hpayload by (apply WORD_LS;exact Hwidth).
rewrite D in Hwidth,Hpayload. unfold fits_item,word_add;rewrite w2n_n2w.
change (w2n (n2w 1:word 64)) with 1.
rewrite N.mod_small by (pose proof (w2n_lt remaining);lia);lia.
Qed.
Lemma short_item_fits (remaining payload:word 64) :
remaining<>n2w 0 -> w2n payload<=w2n (remaining-n2w 1)%w -> fits_item remaining (n2w 1) payload.
Proof. intros nz bound. pose proof (long_item_fits remaining (n2w 0) payload nz) as H.
rewrite WORD_SUB_RZERO in H;apply H;[apply N.le_0_l|exact bound]. Qed.
End Qz39.

Module Qz3a.
Import Base Classical.
Import words.
Import lemmas.
Import list.

Import panSem.
Import Qz39.
Open Scope N_scope.
Definition cursor_offset (base x:word 64) := w2n (x-base)%w.
Lemma cursor_advance base start finish (d:word 64) :
cursor_offset base start<=cursor_offset base finish -> w2n d<=w2n (finish-start)%w ->
cursor_offset base (start+d)%w=cursor_offset base start+w2n d.
Proof.
unfold cursor_offset;intros Le D.
replace (finish-start)%w with ((finish-base)-(start-base))%w in D by stack_removeProof.wring.
rewrite word_sub_w2n in D by (apply WORD_LS;exact Le).
rewrite WORD_ADD_SUB_SYM. unfold word_add at 1;rewrite w2n_n2w,N.mod_small;[reflexivity|].
pose proof (w2n_lt (finish-base)%w);lia.
Qed.
Definition parser_rank remaining depth := 1+2*remaining+depth.
Lemma item_offsets base pos finish h b : cursor_offset base pos<=cursor_offset base finish ->
fits_item (finish-pos)%w h b ->
let payload:=(pos+h)%w in let after:=(payload+b)%w in
cursor_offset base payload=cursor_offset base pos+w2n h /\
cursor_offset base after=cursor_offset base pos+w2n h+w2n b /\ cursor_offset base after<=cursor_offset base finish.
Proof.
intros Le [positive fits] payload after.
assert (H:cursor_offset base payload=cursor_offset base pos+w2n h) by (apply (cursor_advance base pos finish h);[exact Le|lia]).
assert (HB: w2n (h+b)%w=w2n h+w2n b).
{ unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof (w2n_lt (finish-pos)%w);lia]. }
unfold after,payload;rewrite <- WORD_ADD_ASSOC. split;[exact H|].
rewrite (cursor_advance _ _ _ _ Le) by (rewrite HB;exact fits).
rewrite HB. unfold cursor_offset in Le|-*.
replace (finish-pos)%w with ((finish-base)-(pos-base))%w in fits by stack_removeProof.wring.
rewrite word_sub_w2n in fits by (apply WORD_LS;exact Le);lia.
Qed.

(** Each saved frame records the parser position at which its parent resumes,
    the parent end, and the link to the previous frame. *)
Fixpoint frames (mem:word 64->word_lab 64) (floor:N) (base:word 64) (limit:N)
(top finish:word 64) (ends:list (word 64)) : Prop :=
match ends with
| []=>top=n2w 0 /\ cursor_offset base finish<=limit
| outer::rest=>top<>n2w 0 /\ floor<=w2n top /\ floor<=w2n (top+n2w 8)%w /\ floor<=w2n (top+n2w 16)%w /\
mem top=Word finish /\ mem (top+n2w 8)%w=Word outer /\
cursor_offset base finish<=cursor_offset base outer /\
exists prev, mem (top+n2w 16)%w=Word prev /\ frames mem floor base limit prev outer rest
end.
Lemma frames_end_le mem floor base limit top finish ends : frames mem floor base limit top finish ends ->
cursor_offset base finish<=limit.
Proof. revert top finish;induction ends as [|outer rest IH];intros top finish H;cbn [frames] in H.
- exact (proj2 H).
- destruct H as (_ & _ & _ & _ & _ & _ & le & prev & _ & T). exact (N.le_trans _ _ _ le (IH _ _ T)).
Qed.
Lemma protect_frames mem mem' floor newfloor base limit top finish ends :
newfloor<=floor -> (forall a,floor<=w2n a -> mem' a=mem a) ->
frames mem floor base limit top finish ends -> frames mem' newfloor base limit top finish ends.
Proof.
intros F same;revert top finish;induction ends as [|outer rest IH];intros top finish H;[exact H|].
destruct H as (T & S0 & S8 & S16 & E0 & E8 & L & prev & E16 & chain).
cbn [frames];rewrite (same _ S0),(same _ S8),(same _ S16).
repeat split;try assumption;try lia. exists prev;split;[exact E16|apply IH,chain].
Qed.
Lemma descend_or_skip_rank base pos finish limit depth h b flag :
cursor_offset base pos<=cursor_offset base finish -> cursor_offset base finish<=limit ->
fits_item (finish-pos)%w h b -> (flag=n2w 0 \/ 0<w2n h) ->
let payload:=(pos+h)%w in let after:=(payload+b)%w in
parser_rank (limit-cursor_offset base after) depth < parser_rank (limit-cursor_offset base pos) depth /\
(flag<>(n2w 0:word 64) -> parser_rank (limit-cursor_offset base payload) (1+depth) <
parser_rank (limit-cursor_offset base pos) depth).
Proof.
intros L U fit tagged payload after. destruct (item_offsets _ _ _ _ _ L fit) as (P & A & End).
fold payload in P,A,End;fold after in A,End. unfold fits_item in fit;unfold parser_rank;split;[lia|intros nz;destruct tagged;[contradiction|lia]].
Qed.
End Qz3a.

Module Qz3b.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Definition rlp_parse_seed := fold_left add_summary (List.map strlit ["rlp_fail";"rlp_read_length";"rlp_item_header"]) header_costs.
Lemma rlp_header_cost_table {F} : @term_sound F rlp_parse_seed.
Proof. unfold rlp_parse_seed;cbn [List.map fold_left];apply term_add,term_add,term_add,header_costs_sound. Qed.
End Qz3b.

Module Qz3c.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
(** The guard may exit for free. A completed body pays one back-edge tick
    plus its own consumption out of a state-dependent natural potential. *)
Lemma potential_while {F} g body (P:state 64 F -> Prop) (potential:state 64 F -> N)
(step:forall s v r u,P s -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate (body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
match r with
| None | Some panSem.Continue => P u /\ potential u < potential s /\
clock s+potential u <= potential s+clock u
| _ => clock s<=potential s+clock u end) :
forall s r t,P s -> evaluate (While g body,s)=(r,t) -> r<>Some TimeOut ->
clock s<=potential s+clock t.
Proof.
intro s;remember (potential s) as fuel eqn:rank;revert s rank.
induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s rank r t inv E good;subst fuel.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[v]|fs|nm fs]|] eqn:G;try solve [injection E as <- <-;lia].
destruct (bool_decide (v=n2w 0)) eqn:Z;cbn [negb] in E;[injection E as <- <-;lia|].
destruct (clock s=?0) eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
destruct (evaluate(body,dec_clock s)) as [res u] eqn:B.
assert (nt:res<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
specialize (step s v res u inv G ltac:(intro e;apply (proj2 (bool_decide_spec _)) in e;congruence) ltac:(lia) B nt) as H.
destruct res as [res|];[destruct res|];try solve [injection E as <- <-;exact H].
all: destruct H as (P' & smaller & spent);pose proof (IH _ smaller u eq_refl r t P' E good);lia.
Qed.
End Qz3c.

Module Qz3d.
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



Import Qz15 Qz18 Qz1d Qz1c.
Import Qz14 Qz1e.
Import SourceSemantics.
Import HostMemory.
Import Qz1f.
Import ffi.
Import semanticsProps.
Local Opaque guest_table guestAst main_body startup_tree.

Import Qz20.
Import Qzc Qzf Qz21.

Import Qz22 Qz23.

Import Qz27 Qz2d Qz30 Qz31.
Import Qz25 Qz32 Qz33 Qz19.
Import Qz34 Qz13.
Local Transparent guest_table guestAst.
Import Qz37.
Import Qz3b Qz3c.
Definition validator_loop := match function_body guestFn__rlp_validate_items_body with
| Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While g b) _))))=> (g,b)
| _=>(Const (n2w 0),panLang.Skip) end.
Definition validator_table := add_summary rlp_parse_seed (strlit "scratch_alloc").
Definition validator_iteration := summarize validator_table (snd validator_loop).
Definition validator_iteration_ticks := 36893488147419103248.
Lemma validator_iteration_reflects : validator_iteration=Some validator_iteration_ticks.
Proof. vm_compute;reflexivity. Qed.
Lemma validator_table_ok {F} : @term_sound F validator_table.
Proof. exact (term_add _ _ (@rlp_header_cost_table F)). Qed.
Local Opaque validator_table validator_loop rlp_parse_seed.
Theorem validator_iteration_sound {F} : @terminating_budget F (snd validator_loop) validator_iteration_ticks.
Proof. exact (term_summarize validator_table (@validator_table_ok F) (snd validator_loop) validator_iteration_ticks validator_iteration_reflects). Qed.
End Qz3d.

Module Qz3e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3a Qz1 Qz1c Qz3d.
Open Scope N_scope.

Definition restore_slot name i := Assign Local name (panLang.Load One (increment (strlit "top") (n2w i))).
Definition restore_frame := Seq (restore_slot (strlit "pos") 0)
(Seq (restore_slot (strlit "end") 8) (restore_slot (strlit "top") 16)).



Lemma restore_slot_state {F} (s t:state 64 F) key i top w :
has_word s (strlit "top") top -> memory s (top+n2w i)%w=Word w ->
evaluate(restore_slot key i,s)=(None,t) ->
t=set_locals (locals s |+ (key,ValWord w)) s.
Proof.
intros T M E;unfold restore_slot in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
pose proof (increment_eval s _ _ (n2w i) T) as A.
assert (L:forall v, eval s (panLang.Load One (increment (strlit "top") (n2w i)))=Some v -> v=ValWord w).
{ intros v H;change (match eval s (increment (strlit "top") (n2w i)) with
| Some (Val (Word a))=>mem_load One a (memaddrs s) (memory s) (structs s)
| _=>None end=Some v) in H.
rewrite A in H;cbn [ValWord mem_load mem_load_f] in H.
destruct (classical_dec (pred_set.IN (top+n2w i)%w (memaddrs s)));[rewrite M in H;injection H as <-;reflexivity|discriminate H]. }
destruct (eval s _) as [v|] eqn:V;[|discriminate E].
specialize (L _ eq_refl);subst v;destruct (is_valid_value _ _ _ _);[injection E as <-;reflexivity|discriminate E].
Qed.

Theorem restore_frame_state {F} (s t:state 64 F) top finish floor base limit outer rest :
has_word s (strlit "top") top -> frames (memory s) floor base limit top finish (outer::rest) ->
evaluate(restore_frame,s)=(None,t) ->
exists prev, frames (memory t) floor base limit prev outer rest /\
cursor_offset base finish<=cursor_offset base outer /\
t=set_locals (((locals s |+ (strlit "pos",ValWord finish)) |+ (strlit "end",ValWord outer)) |+ (strlit "top",ValWord prev)) s.
Proof.
intros T (_ & _ & _ & _ & M0 & M8 & le & prev & M16 & chain) E.
destruct (seq_done _ _ _ _ E) as (u & A & tail).
destruct (seq_done _ _ _ _ tail) as (v & B & C).
assert (M0':memory s (top+n2w 0)%w=Word finish) by (rewrite (proj1 WORD_ADD_0);exact M0).
apply (restore_slot_state _ _ _ _ _ _ T M0') in A;subst u.
apply (restore_slot_state _ _ _ _ top outer) in B;[subst v| |exact M8].
- apply (restore_slot_state _ _ _ _ top prev) in C;[subst t| |exact M16].
+ exists prev;repeat split;assumption || reflexivity.
+ unfold has_word;cbn [locals set_locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold has_word;cbn [locals set_locals];rewrite FLOOKUP_UPDATE;exact T.
Qed.
End Qz3e.

Module Qz3f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1 Qz3a Qz3e Qz3d Qz1c.
Open Scope N_scope.

Definition stack_floor {F} (s:state 64 F) floor :=
exists p low:word 64, FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p) /\
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord low) /\ w2n p=floor /\ w2n low<=floor.

Definition running_parser {F} (s:state 64 F) base limit pos finish top floor ends :=
has_word s (strlit "pos") pos /\ has_word s (strlit "end") finish /\
has_word s (strlit "top") top /\ cursor_offset base pos<=cursor_offset base finish /\
frames (memory s) floor base limit top finish ends /\ (ends<>[] -> stack_floor s floor).

Definition live_rank base limit pos (ends:list (word 64)) :=
parser_rank (limit-cursor_offset base pos) (N.of_nat (List.length ends)).
Definition parser_invariant {F} base limit (s:state 64 F) n :=
(has_word s (strlit "go") (n2w 0) /\ n=0) \/
exists pos finish top floor ends, running_parser s base limit pos finish top floor ends /\
n=live_rank base limit pos ends.

Lemma pop_preserves_parser {F} (s t:state 64 F) base limit pos finish top floor ends :
running_parser s base limit pos finish top floor ends -> pos=finish -> top<>n2w 0 ->
evaluate(restore_frame,s)=(None,t) ->
exists n, n<live_rank base limit pos ends /\ parser_invariant base limit t n.
Proof.
intros (P & E & T & le & chain & Floor) -> nz R.
destruct ends as [|outer rest];[destruct chain;contradiction|].
destruct (restore_frame_state _ _ _ _ _ _ _ _ _ T chain R) as (prev & tail & order & U).
exists (live_rank base limit finish rest);split.
- unfold live_rank;cbn [List.length];rewrite Nat2N.inj_succ;unfold parser_rank;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold running_parser;subst t.
assert (Hfloor:stack_floor s floor) by (apply Floor;discriminate).
unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.

Definition complete_item := match snd validator_loop with If _ p _=>p | _=>panLang.Skip end.
Example complete_item_shape :
complete_item = If (Cmp asm.Equal (Var Local (strlit "top")) (Const(n2w 0)))
(Assign Local (strlit "go") (Const (n2w 0))) restore_frame.
Proof. reflexivity. Qed.
Lemma finish_preserves_parser {F} (s t:state 64 F) base limit pos finish top floor ends :
running_parser s base limit pos finish top floor ends -> pos=finish ->
evaluate(complete_item,s)=(None,t) ->
exists n,n<live_rank base limit pos ends /\ parser_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct I as (Pos & End & Top & Ord & Stack & Floor).
rewrite Top in E;cbn [ValWord asm.word_cmp] in E.
destruct (decide (top=n2w 0)) as [->|Diff].
- change (evaluate (Assign Local (strlit "go") (Const (n2w 0)),s)=(None,t)) in E.
destruct (local_assignment _ _ _ _ E) as (v & H & L);injection H as <-.
exists 0;split;[unfold live_rank,parser_rank;lia|left;split;[|reflexivity]].
unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert (Z:bool_decide (top=n2w 0)=false) by (destruct (bool_decide (top=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply (pop_preserves_parser s t base limit pos finish top floor ends);
[unfold running_parser;auto 8|exact P|exact Diff|exact E].
Qed.
End Qz3f.
